-- Prove2me | Definitions.hex_7f.hex_8c.Def_GRHReadableT005
-- name    : GRHReadableT005
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:16:44.136179+00:00
-- url     : https://prove2.me/theorems/7f8c1f40-e0d1-516d-a816-86e0bc8ac605
-- title:
--   Definitions bundle GRHReadableT005 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 279 declarations of that development: 81 definitions, 9 inductive types or structures, 21 instances, 166 theorems and 2 other declarations. The definitions and types are `GRHReadable.CategoryTheory.Abelian.Ext.toTotalH`, `GRHReadable.CategoryTheory.Functor.mulPairing`, `GRHReadable.CategoryTheory.Subfunctor.whisker`, `GRHReadable.New.AutChar`, `GRHReadable.New.AutChar.baseChange`, `GRHReadable.New.CMType`, `GRHReadable.New.Cohomology.centrePrime`, `GRHReadable.New.DiscreteUnits.ofBase`, `GRHReadable.New.DiscreteUnits.ofNeZero`, `GRHReadable.New.DoubleCosets`, `GRHReadable.New.FinPlace.below`, `GRHReadable.New.Floors.IsHermitianUnit`, `GRHReadable.New.HasFiniteType`, `GRHReadable.New.HasStableLifts`, `GRHReadable.New.HeckeChar`, `GRHReadable.New.IsAdelic`, `GRHReadable.New.IsPlaceOver`, `GRHReadable.New.IsSmoothRep`, `GRHReadable.New.IsStarStable`, `GRHReadable.New.IsValuationPair`, `GRHReadable.New.QZ.ofZMod`, `GRHReadable.New.QZChar`, `GRHReadable.New.QZChar.abelianLift`, `GRHReadable.New.QZChar.ker`, `GRHReadable.New.QZChar.toHom`, `GRHReadable.New.Rows.variableMinor`, `GRHReadable.New.Shape.Form.G`, `GRHReadable.New.Shape.Form.besselFixer`, `GRHReadable.New.Shape.Form.besselU`, `GRHReadable.New.Shape.Form.besselU0`, `GRHReadable.New.Space`, `GRHReadable.New.Space.embFin`, `GRHReadable.New.Space.ratEmbed`, `GRHReadable.New.Space.toRatCoords`, `GRHReadable.New.Space.xFin`, `GRHReadable.New.U.kroneckerHom`, `GRHReadable.New.Variety.Cocycle`, `GRHReadable.New.Variety.Cocycle.extension`, `GRHReadable.New.Variety.H.pushHom`, `GRHReadable.New.Variety.PadicTest` and 50 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharacter`, `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Adeles.IdeleModulus`, `Lib.Adelic.Adeles.StrongApproximation`, `Lib.Adelic.Hecke.Basic`, `Lib.Adelic.Hecke.ClassSums`, `Lib.Adelic.Unitary.Defs`, `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.HeckeCharacter.Basic`, `Lib.ClassField.Places.GaloisDefs`, `Lib.ClassField.Places.Ideles`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.Cohomology.Etale.Basic`, `Lib.Cohomology.Etale.RelativeChains`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.Cohomology.Hodge.Site`, `Lib.Cohomology.LerayHirsch`, `Lib.Cohomology.ProjectiveLine.ChernClass`, `Lib.GaloisRep.BaseChange.Defs`, `Lib.GaloisRep.Hilbert90.TameActions`, `Lib.General.Algebra.CohomologyBaseChange`, `Lib.General.Groups.BesselGroups`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Groups.ProfiniteCharacters`, `Lib.General.LinearAlgebra.IntegralLattices`, `Lib.General.LinearAlgebra.MatrixPolynomials`, `Lib.General.Measure.HaarModulus`, `Lib.General.NumberTheory.EmbeddingsAndDifferent`, `Lib.PadicComparison.Descent.TestCategory`, `Lib.PadicComparison.HodgeTate.ExtCocycles`, `Lib.Weil.DualPair.Kronecker`.
--
--   **Imports.** It imports the bundles `GRHReadableT000` and `GRHReadableT001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT013`, `GRHReadableT014`, `GRHReadableT015`, `GRHReadableT016`, `GRHReadableT017`, `GRHReadableT018`, `GRHReadableT019`, `GRHReadableT020` and `GRHReadableT021`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_46.hex_33.Def_GRHReadableT000
import Definitions.hex_df.hex_e9.Def_GRHReadableT001

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.toAdele_half_add_half _root_.GRHReadable.New.volume_Ô _root_.GRHReadable.Subgroup.FixesLeft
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

instance (priority := low) instPlaceEmbedding : PlaceEmbedding E where
  Φ := InfinitePlace.embedding
  mk_Φ := InfinitePlace.mk_embedding

/-- A CM number field E together with a choice, for each infinite place w of E, of a complex
embedding of E that induces w.
So `[CMType E]` includes the hypothesis that E is a CM number field. -/
class CMType extends NumberField E, IsCMField E, PlaceEmbedding E

variable [NumberField E]

variable {E} (w : FinPlace E)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
  {w : FinPlace K} (x : 𝓞 K)

/-! ### Valuations on the completions -/

/-! ### Functoriality in the number field -/

/-- For an extension L/K, the finite place of K below the finite place w of L. -/
abbrev FinPlace.below (K : Type*) [Field K] [Algebra K L] (w : FinPlace L) : FinPlace K :=
  comap (algebraMap K L) w

variable {u : FinPlace K} {w : FinPlace L}

/-! ### CM fields: complex conjugation and roots of unity -/

variable [IsCMField E]

/-- An embedding f : K → L of CM fields commutes with complex conjugation. -/
lemma map_star_CM [IsCMField K] [IsCMField L] (x : K) : f (star x) = star (f x) := by
  -- apply a complex embedding `φ` of `L`; `map_star_complex` holds for `φ ∘ f` and for `φ`
  let φ : L →+* ℂ := Φ Classical.ofNonempty
  exact φ.injective ((map_star_complex (φ.comp f) x).trans (map_star_complex φ (f x)).symm)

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

/-! ### The completions at finite places -/

deriving instance PolishSpace for LocField

/-! ### The topology of the finite adeles -/

/-! ### Density of `𝓞 E` and `E`, and complex conjugation -/

/-- Every finite adele is the sum of an element of `E` and an integral finite adele. -/
lemma exists_sub_mem_Ô (x : 𝔸f E) : ∃ a : E, x - a ∈ Ô E :=
  denseRange_algebraMap_finAdele.exists_mem_open (isOpen_Ô.preimage (by fun_prop)) ⟨x, by simp⟩

end New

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

section AdeleMap

open _root_.NumberField

namespace New

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [Field M]
  [NumberField M] (g : L →+* M) (f : K →+* L)

variable [NumberField L]

variable [IsCMField K] [IsCMField L]

/-- For CM fields, the map of finite adeles induced by an embedding commutes with complex
conjugation. -/
lemma adeleMap_star : ∀ x : 𝔸f K, adeleMap f (star x) = star (adeleMap f x) :=
  denseRange_algebraMap_finAdele.eq (by simp [map_star_CM])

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

attribute [local instance] rightUniformSpace isUniformAddGroup_of_addCommGroup
  completeSpace_of_weaklyLocallyCompactSpace

/-- For a finite basis b of L over K, the linear map sending a family (a_i) of finite adeles of
K to the finite adele ∑ a_i b_i of L. -/
abbrev adeleCombination : (ι → 𝔸f K) →ₗ[𝔸f K] 𝔸f L :=
  Fintype.linearCombination (𝔸f K) ((↑) ∘ b : ι → 𝔸f L)

attribute [local simp] _root_.GRHReadable.New.algebraMap_eq_finAdeleIncl
/-- On the coordinates of `x : L` in the basis `b`, viewed as adeles of `K`, the map
`New.adeleCombination` returns `x`, viewed as an adele of `L`. -/
lemma adeleCombination_repr (x : L) :
    adeleCombination b (Pi.map (fun _ : ι ↦ ((↑) : K → 𝔸f K)) (b.repr x)) = (x : 𝔸f L) := by
  conv_rhs => rw [← b.sum_repr x]
  simp [smul_def, Fintype.linearCombination]

lemma continuous_adeleCombination : Continuous (adeleCombination b) := by
  change Continuous fun a : ι → 𝔸f K ↦ ∑ i : ι, finAdeleIncl K L (a i) * (b i : 𝔸f L)
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_adeleMap _).comp (continuous_apply i)).mul_const _

/-- Let `b` be a basis of `L / K` with dual basis `b.traceDual` for the trace form, and let `U` be a
closed set of finite adeles of `K` that contains `N * Ô K`, with `N ≠ 0` (`Ô K` is the ring of
integral finite adeles). If `(∑ a j • b j) * (b.traceDual i / N)` is integral, then `a i ∈ U`. -/
lemma apply_mem_of_adeleCombination_mul_traceDual_mem_Ô [DecidableEq ι] {U : Set (𝔸f K)}
    (hU : IsClosed U) {N : ℕ} (hN : N ≠ 0) (h_sub : ∀ x ∈ Ô K, (N : 𝔸f K) * x ∈ U)
    (i : ι) (a : ι → 𝔸f K)
    (ha_int : adeleCombination b a * algebraMap L (𝔸f L) (b.traceDual i / N) ∈ Ô L) : a i ∈ U := by
  let d : L := b.traceDual i / N
  have h_closed : IsClosed {a : ι → 𝔸f K | adeleCombination b a * d ∈ Ô L → a i ∈ U} :=
    isClosed_imp (isOpen_Ô.preimage ((continuous_adeleCombination b).mul_const _))
      (hU.preimage (continuous_apply i))
  -- By density it suffices to look at the coordinates of an element `x` of `L`.
  refine isClosed_property (DenseRange.piMap fun _ : ι ↦ denseRange_algebraMap_finAdele) h_closed
    (fun c hc ↦ ?_) a ha_int
  obtain ⟨x, rfl⟩ := b.equivFun.surjective c
  have h_int : IsIntegral ℤ (x * d) := by
    simpa [adeleCombination_repr, ← map_mul, algebraMap_mem_Ô] using hc
  -- The `i`-th coordinate of `x` is the trace of `x * b.traceDual i`.
  have h_trace : b.repr x i = N * trace K L (x * d) := by
    rw [← nsmul_eq_mul, ← map_nsmul]
    simp [d, ← mul_div_assoc, ← traceForm_apply, ← Basis.traceDual_repr_apply, hN]
  simpa [h_trace] using h_sub _ (algebraMap_mem_Ô.2 (isIntegral_trace h_int))

/-- For a finite basis `b` of `L / K`, the topology on families of finite adeles of `K` is induced
from the finite adeles of `L` by the map `adeleCombination b`, `(a i) ↦ ∑ a i • b i`. -/
lemma isInducing_adeleCombination : Topology.IsInducing (adeleCombination b) := by
  classical
  -- The map is continuous, so it suffices that each coordinate is small where the sum is small.
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2
    (le_antisymm ((continuous_adeleCombination b).tendsto' 0 0 (map_zero _)).le_comap ?_)
  rw [nhds_pi, Filter.le_pi]
  intro i
  refine (closed_nhds_basis (0 : 𝔸f K)).tendsto_right_iff.2 fun U ⟨hU, hU_closed⟩ ↦ ?_
  obtain ⟨N, hN, h_sub⟩ := mem_nhds_zero_finAdele_iff.1 hU
  have h_nhds : {z : 𝔸f L | z * algebraMap L (𝔸f L) (b.traceDual i / N) ∈ Ô L} ∈ nhds 0 :=
    (isOpen_Ô.preimage (continuous_mul_const _)).mem_nhds (by simp)
  -- Where the sum lies in this neighbourhood of `0`, the `i`-th coordinate lies in `U`.
  filter_upwards [Filter.preimage_mem_comap h_nhds] with a ha
  exact apply_mem_of_adeleCombination_mul_traceDual_mem_Ô b hU_closed hN h_sub i a ha

/-- For a finite basis `b` of `L` over `K`, the map `adeleCombination b`, `(a i) ↦ ∑ a i • b i`,
from families of finite adeles of `K` to the finite adeles of `L` is a homeomorphism.

Known result: base change for the finite adeles of a number field. -/
lemma isHomeomorph_adeleCombination : IsHomeomorph (adeleCombination b) := by
  have h_ind : Topology.IsInducing (adeleCombination b) := isInducing_adeleCombination b
  -- The range is complete, hence closed, and it contains the dense image of `L`.
  have h_closed : IsClosed (Set.range (adeleCombination b)) :=
    (AddMonoidHom.isUniformInducing_of_isInducing h_ind).isComplete_range.isClosed
  have h_surj : Function.Surjective (adeleCombination b) :=
    isClosed_property denseRange_algebraMap_finAdele h_closed fun x ↦ ⟨_, adeleCombination_repr b x⟩
  exact isHomeomorph_iff_isEmbedding_surjective.2 ⟨h_ind.isEmbedding, h_surj⟩

/-- A finite basis of L over K, viewed as a basis of the finite adeles of L over the finite
adeles of K. -/
def adeleBasis : Basis ι (𝔸f K) (𝔸f L) :=
  ofEquivFun
    (LinearEquiv.ofBijective (adeleCombination b) (isHomeomorph_adeleCombination b).bijective).symm

end New

end AdeleBaseChange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CongruenceSubgroups
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

section

variable [Countable m] [Countable n] [Monoid R] [TopologicalSpace R] [ContinuousMul R]
  [PolishSpace R]

variable [MeasurableSpace R] [BorelSpace R]

instance instBorelSpaceUnits_solutions : BorelSpace Rˣ := by
  borelize Rˣ
  use (continuous_val.measurableEmbedding val_injective).comap_eq

end

/-! ### Special matrices -/

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R}

/-- The diagonal matrix of a vector of signs ε is its own inverse. -/
lemma signMatrix_mul_self (ε : n → ℤˣ) : signMatrix ε * signMatrix ε = 1 := by
  simp [signMatrix, ← Int.cast_mul]

/-- The transpose of g, as an element of GL_n(R). -/
@[simps]
def transposeGL (g : GL n R) : GL n R where
  val := gᵀ
  inv := g⁻¹.1ᵀ
  val_inv := by simp [← transpose_mul]
  inv_val := by simp [← transpose_mul]

/-! ### Integral matrices and congruence subgroups -/

end Matrices

/-! ### Unitary groups -/

section Unitary

variable {m n R S : Type*} [Fintype n] [CommRing R] [CommRing S] [StarRing R] [StarRing S]

variable [DecidableEq n]

variable {J : Matrix n n R}

namespace U

/-- For g in the unitary group U(J), one has J g⁻¹ = gᴴ J. -/
lemma form_mul_inv_eq (g : U J) : J * ((g⁻¹ : U J) : Matrix n n R) = (g : Matrix n n R)ᴴ * J :=
  (mul_inv_eq_iff_eq_mul g.val).mpr (mem_U.mp g.prop).symm

end U

end Unitary

/-! ### Topology of unitary groups -/

section Topology

variable {m n R S : Type*} [DecidableEq n] [Fintype n] [CommRing R] [StarRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

instance instLocallyCompactSpaceSubtypeGeneralLinearGroupMemSubgroupUOfT2Space (J : Matrix n n R) [T2Space R] [LocallyCompactSpace R] : LocallyCompactSpace (U J) :=
  (isClosed_U J).locallyCompactSpace

variable {J : Matrix n n R} [T2Space R]

/-- For a complex matrix J, the unitary group U(J) carries the Borel σ-algebra of its topology. -/
instance U.borelSpace {J : Matrix n n ℂ} : BorelSpace (U J) := inferInstance

end Topology

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.AdditiveCharacter
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.AddChar end GRHReadable.AddChar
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

/-- Every class of finite adeles modulo `Ô` contains an element of `E`. -/
lemma mk_algebraMap_surjective :
    Function.Surjective ((mk' (Ô E).toAddSubgroup).comp (algebraMap E (𝔸f E) : E →+ 𝔸f E)) := by
  rintro ⟨x⟩
  exact (exists_sub_mem_Ô x).imp fun a ha ↦ (eq_iff_sub_mem.mpr ha).symm

/-- The standard additive character of the finite adeles: ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for any
a in E with x − a integral. -/
def ψf : AddChar (𝔸f E) Circle :=
  -- `𝐞 ∘ tr` on `E` kills the algebraic integers, so it descends along the surjection
  -- `E → 𝔸f E ⧸ Ô E`; compose with the quotient map `𝔸f E → 𝔸f E ⧸ Ô E`.
  toAddMonoidHomEquiv.symm <|
    AddMonoidHom.comp
      (((mk' (Ô E).toAddSubgroup).comp (algebraMap E (𝔸f E))).liftOfSurjective
        (mk_algebraMap_surjective E)
        ⟨AddMonoidHom.mk' (fun a : E ↦ 𝐞 (trace ℚ E a)) (by aesop (add simp map_add_eq_mul)),
          fun a ha ↦ fourierChar_trace_eq_one E (algebraMap_mem_Ô.1 (by aesop))⟩)
      (mk' (Ô E).toAddSubgroup)

/-- The standard additive character of `New.𝔸 E` (the adele ring when E is totally complex): the
product of exp(−2πi ∑_w 2 Re x_w) over the infinite places and ψ_f of the finite part. -/
def stdAddChar : AddChar (𝔸 E) Circle where
  toFun x := 𝐞 (-∑ w : InfinitePlace E, 2 * (x.1 w).re) * ψf E x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    simp [mul_add, Finset.sum_add_distrib, map_add_eq_mul]
    grind

variable {E} {n : Type*} (w : FinPlace E) [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

instance instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU : LocallyCompactSpace (U J) := inferInstance

/-! ### The finite character, and further instances -/

/-- On an element `a` of `E` the finite character `ψf` takes the value `exp (2πi Tr_{E/ℚ} a)`. -/
lemma ψf_coe (a : E) : ψf E a = 𝐞 (trace ℚ E a) := by
  -- `ψf` is defined by descending `𝐞 ∘ tr` along the surjection `π`
  let π : E →+ 𝔸f E ⧸ (Ô E).toAddSubgroup := (mk' _).comp (algebraMap E (𝔸f E) : E →+ 𝔸f E)
  simp only [ψf, AddChar.toAddMonoidHomEquiv_symm_apply, AddMonoidHom.coe_comp, Function.comp_apply]
  exact congrArg Additive.toMul
    (AddMonoidHom.liftOfRightInverse_comp_apply π _ _ _ a)

/-- The finite character `ψf` is trivial on the ring `Ô E` of integral finite adeles. -/
lemma ψf_eq_one_of_mem {x : 𝔸f E} (h : x ∈ Ô E) : ψf E x = 1 := by
  simp [ψf, (eq_zero_iff (N := (Ô E).toAddSubgroup) x).mpr h]

deriving instance SecondCountableTopology, T2Space for 𝔸f E, 𝔸 E

end New

end AdditiveCharDefs

/-! ## Rational points as a cocompact lattice of covolume one -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

/-- The set Γ\G/K of double cosets of a group G with respect to subgroups Γ and K. -/
abbrev DoubleCosets : Type _ := DoubleCoset.Quotient (Γ : Set G) K

variable {π Γ K H} {Δ : Type*} [Group Δ]

/-- The class sum of f: the sum over the double cosets c in Γ\G/K of f(g_c)/#(Γ ∩ g_c K g_c⁻¹), g_c
a chosen representative. For f left invariant under Γ and right invariant under K the choice of
representatives does not matter (`New.classSum_eq_finsum_of_rep`). -/
def classSum [Module ℚ W] (Γ K : Subgroup G) (f : G → W) : W :=
  ∑ᶠ c : DoubleCoset.Quotient (Γ : Set G) K, (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ • f c.out

/-! ### Open and compact subgroups of a topological group -/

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
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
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

section Components

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  (w : FinPlace E)

/-! ### Adelic matrices and their local components -/

variable {R : Type _} [CommRing R] {O : Subring R}

/-! ### Topology of integral and congruence subgroups -/

/-- The units of the ring of matrices with entries in a subring O form the group `intGL n O` of
invertible matrices that, with their inverses, have entries in O. -/
lemma units_matrix_eq_intGL : (O.matrix (n := n)).units = intGL n O := by
  ext
  exact mem_intGL.symm

/-- If a subring O of R, a commutative ring with a topology, is open, then GL_n(O) = `intGL n O` is
open in GL_n(R). -/
lemma isOpen_intGL [TopologicalSpace R] (h : IsOpen (O : Set R)) : (intGL n O).IsOpen := by
  rw [← units_matrix_eq_intGL]
  exact (O.matrix (n := n)).isOpen_units h.matrix

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- If a subring O of a Hausdorff topological ring R is compact, then GL_n(O) = `intGL n O` is
compact. -/
lemma isCompact_intGL [T2Space R] (h : IsCompact (O : Set R)) :
    IsCompact (intGL n O : Set (GL n R)) := by
  rw [← units_matrix_eq_intGL]
  exact (O.matrix (n := n)).units_isCompact h.matrix

end Components

/-! ### The local and adelic groups -/

section Groups

variable {E : Type*} [Field E] [NumberField E] (n : Type*) [Fintype n] [DecidableEq n]
  (w : FinPlace E)

variable (E) [IsCMField E]

/-- The subgroup K_0 = G_f ∩ GL_n(Ô) of the finite adelic unitary group, the stabiliser of the
standard lattice Ô^n. -/
def stdLevel : Subgroup (Gf E n) := (intGL n (Ô E)).subgroupOf (U 1)

end Groups

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

lemma isOpen_stdLevel : (stdLevel E n).IsOpen := (isOpen_intGL isOpen_Ô).preimage_val

lemma isCompact_stdLevel : IsCompact (stdLevel E n : Set (Gf E n)) :=
  (isCompact_intGL isCompact_Ô).preimage_val (isClosed_U _)

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

deriving instance LocallyCompactSpace, BorelSpace, IsTopologicalGroup for Gf E n, G E s

attribute [local simp] _root_.GRHReadable.New.G.adeleMatrix
/-- The Haar measure on `New.Gf` that gives `New.stdLevel` mass one. -/
instance instMeasureSpaceGf : MeasureSpace (Gf E n) where
  volume := haarMeasure ⟨⟨_, isCompact_stdLevel⟩, by simp [isOpen_stdLevel.interior_eq]⟩

/-- For a CM field `E`, the standard level `stdLevel E n` has measure 1 under `volume` on the finite
adelic unitary group `Gf E n` (matrices g over the finite adeles with gᴴg = 1). Here `stdLevel E n`
is the compact open subgroup G_f ∩ GL_n(Ô), the stabiliser of the standard lattice Ô^n. -/
@[simp]
lemma volume_stdLevel : volume (stdLevel E n : Set (Gf E n)) = 1 := haarMeasure_self

end

attribute [local simp] G.adeleMatrix

variable (E : Type*) [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-! ### Hermitian spaces with a point -/

/-- A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
diag(s) at the infinite places and 1 at the finite places. -/
structure Space (n : Type*) [Fintype n] [DecidableEq n] (s : n → ℤˣ) where
  /-- The matrix over `E` of the hermitian form. -/
  J : Matrix n n E
  /-- The point, an invertible adelic matrix. -/
  x : GL n (𝔸 E)
  /-- In the basis `x` the form is `diag s` at the infinite places and `1` at the finite places. -/
  gram_point : x.1ᴴ * J.map toAdele * x.1 = stdForm E s

namespace Space

variable {E} (V : Space E n s)

/-- For a space (J, x), the isomorphism g ↦ x g x⁻¹ from G to the adelic unitary group U(J)(𝔸). -/
def toRatCoords : G E s ≃* U (V.J.map toAdele) := G.toUnitary.trans (U.conj V.x V.gram_point)

/-- For a space (J, x), the homomorphism γ ↦ x⁻¹ γ x from the rational unitary group U(J)(E) to
G. -/
def ratEmbed : U V.J →* G E s := V.toRatCoords.symm.toMonoidHom.comp (U.map toAdele (by simp) rfl)

/-- For a space (J, x), the homomorphism U(J)(E) → G_f sending γ to the finite part of x⁻¹ γ x. -/
def embFin : U V.J →* Gf E n := (MonoidHom.snd ..).comp V.ratEmbed

end Space

variable (n)

/-- The definite space I_n with J = 1 and x = 1, the hermitian form given by the sum of the norms
of the coordinates. -/
@[simps]
def stdSpace : Space E n 1 where
  J := 1
  x := 1
  gram_point := by simp [stdForm, ← Pi.one_def, Prod.mk_one_one]

end Levels

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.EmbeddingsAndDifferent
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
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

/-- For a totally complex number field `E`, a product over all complex embeddings is a product over
the infinite places `v` of the factors at the embedding `Φ v` chosen at `v` and at its conjugate. -/
@[to_additive]
lemma prod_embeddings_eq_prod_pairs {E : Type*} [Field E] [IsTotallyComplex E] [NumberField E]
    [PlaceEmbedding E] {M : Type*} [CommMonoid M] (F : (E →+* ℂ) → M) :
    ∏ σ : E →+* ℂ, F σ = ∏ v : InfinitePlace E, F (Φ v) * F (conjugate (Φ v)) := by
  -- Group the embeddings by places: above `v` lie exactly `Φ v` and its conjugate, which differ.
  rw [← prod_fiberwise _ mk F]
  refine prod_congr rfl fun v _ ↦ ?_
  apply prod_eq_mul <;> grind [mk_Φ, mk_eq_iff]

end New.Variety

end Embeddings
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.StrongApproximation
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard character, self-duality, strong approximation and one-sided Poisson summation

Let `E` be a totally complex field with adele ring `New.𝔸 E`, and let `New.toAdele` be the diagonal
embedding of `E`. `New.stdAddChar` is the standard additive character, and its finite part `New.ψf`
is trivial on the integral adeles `New.Ô`. The file shows that, over a CM field, rational points of
unitary groups are discrete in the adelic group. It treats the conductor and nondegeneracy of the
character, proves that `E` is its own annihilator (also for matrices), and proves strong
approximation for adeles and adelic matrices. It ends with a one-sided Poisson summation inequality
and the compact open group given by the inverse different among self-adjoint finite adeles.

## Main definitions and results

* `New.Space.discreteTopology_Gamma`: `New.Space.Γ` is discrete, because the rational matrices
  `New.ratMatrices` are discrete among the adelic ones. So the image under `New.Space.ratEmbed` of
  any subgroup is discrete.
* `New.stdAddChar_toAdele`, `New.mem_ratAdeles_of_stdAddChar_eq_one`: for `E` totally complex,
  `New.stdAddChar` is trivial on `E`. An adele that pairs trivially with all of `E` lies in `E`. So
  `E` is its own annihilator.
* `New.isDualFamily_ratAdeles`: the characters `x ↦ stdAddChar E (toAdele a * x)`, `a : E`, form a
  dual family for the adeles modulo `E`.
* `New.isDualFamily_ratMatrices`: the same for matrices, with the trace pairing.
* `New.strong_approximation`: strong approximation; `E` plus the adeles supported on a nonempty set
  `S` of finite places is dense in the adeles.
* `New.Exchange.denseRange_rat_matrix_add`: strong approximation for matrices.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of integral finite adeles.
* `New.PlaceEmbedding.Φ`: a chosen complex embedding `Φ w` of `E` for each infinite place `w`; the
  adele ring `New.𝔸 E` is the product of one copy of `ℂ` for each `w` with `New.𝔸f E`.
* `New.ratAdeles`, `New.ratMatrices`: the images of `E` and of the matrices over `E` under
  `New.toAdele`, as additive subgroups.
* `New.IsDualFamily B₀ χ`: `i ↦ χ i` is an injective homomorphism to the continuous unitary
  characters trivial on `B₀`, and the common kernel of the `χ i` lies in `B₀`.

## Relation to the literature

Known result: Self-duality of a number field in its adeles, strong approximation and a Poisson
inequality. For totally complex fields only, the field is shown to be its own annihilator and the
pairing is shown to be non-degenerate. Strong approximation omits a nonempty set of finite places
and is deduced from duality. Poisson summation is proved only as an inequality, for nonnegative
integrable functions that are lower semicontinuous at the rational points of the sum. Source: J.
Tate, Fourier analysis in number fields and Hecke's zeta-functions, thesis 1950, in Cassels-Fröhlich
ch. XV, Theorem 4.1.4; for strong approximation, Cassels, ch. II §15.

See also `Lib.Adelic.Unitary.WeakApproximation`.
-/

/-!
## Rational points of a space embed injectively and discretely

For a hermitian space `V = (J, x)` (`New.Space`: a matrix `J` over the CM field `E` and an adelic
change of basis `x` that brings it to the standard form), `New.Space.ratEmbed` sends a rational
point `γ` of the unitary group of `J` to `x⁻¹ γ x` in the adelic group `New.G` (its underlying
adelic matrix is `adeleMatrix`), and `New.Space.embFin` is its finite part.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Function _root_.Subtype

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

/-- The ring of finite adeles is nontrivial, since it maps to the completion at a finite place. -/
instance instNontrivial𝔸f {E : Type*} [Field E] [NumberField E] : Nontrivial (𝔸f E) := by
  obtain ⟨w⟩ : Nonempty (FinPlace E) := (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum
    (RingOfIntegers.not_isField E)).nonempty
  exact (evalAt w).domain_nontrivial

namespace Space

/-- For a space `V = (J, x)`, the finite part of the change of basis `x`, in `GL n (𝔸f E)`. -/
@[local simp]
noncomputable def xFin : GL n (𝔸f E) := V.x.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))

/-- For a space `V = (J, x)` and `γ` in the rational unitary group `U V.J`, the finite part
`V.embFin γ` of `x⁻¹ γ x` is, in `GL n (𝔸f E)`, the conjugate of `γ` by the finite part
`V.xFin` of `x`. -/
lemma coe_embFin (γ : U V.J) : (V.embFin γ : GL n (𝔸f E)) =
    V.xFin⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) (γ : GL n E) * V.xFin := by
  change GeneralLinearGroup.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
    (V.x⁻¹ * GeneralLinearGroup.map toAdele (γ : GL n E) * V.x) = _
  rw [map_mul, map_mul, map_inv]
  rfl

/-- For the standard space (`J = 1`, `x = 1`), the finite part of the embedding of rational points
applies `E → 𝔸f E` to each entry. -/
@[simp]
lemma _root_.GRHReadable.New.stdSpace_embFin (γ : U (stdSpace E n).J) :
    ((stdSpace E n).embFin γ).val = GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ := by
  simp [coe_embFin]

end Space

end New

/-!
## The standard adelic additive character: conductor, nondegeneracy, E self-dual

The finite part `New.ψf` sends `a` in `E` to exp(2πi Tr a).

* `New.forall_ψf_mul_eq_one_iff`: the annihilator of `New.Ô` is given by the inverse different.
-/

namespace New

open _root_.NumberField _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.GRHReadable.AddChar _root_.AddChar _root_.FractionalIdeal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Variety _root_.Algebra _root_.Int _root_.Finset.Int _root_.NumberField.InfinitePlace

variable {E : Type*} [Field E] [NumberField E]

/-! ### The finite character -/

@[fun_prop]
lemma continuous_ψf : Continuous (ψf E) := by
  -- a character that is trivial on the open subring `Ô E` is continuous at zero
  have h_cont : ContinuousOn (ψf E) (Ô E) := continuousOn_const.congr fun _ ↦ ψf_eq_one_of_mem
  have h_zero : ContinuousAt (ψf E) 0 := isOpen_Ô.continuousOn_iff.1 h_cont (zero_mem _)
  exact continuous_of_continuousAt_one (toMonoidHom (ψf E)) h_zero

/-- The standard character at an adele `x` is `exp (-2πi ∑ w, 2 Re x_w)`, the sum being over the
infinite places, times `ψf E` of the finite part. -/
lemma stdAddChar_eq_mul_ψf (x : 𝔸 E) :
    stdAddChar E x = Real.fourierChar (-∑ w : InfinitePlace E, 2 * (x.1 w).re) * ψf E x.2 := rfl

@[fun_prop]
lemma continuous_stdAddChar : Continuous (stdAddChar E) := by
  simp only [funext stdAddChar_eq_mul_ψf]
  fun_prop

/-- For a finite adele `x` of `E`, the character `ψf E` (the finite part of the standard additive
character) is trivial on `u * x` for all integral finite adeles `u ∈ Ô E` if and only if `d * x`
is integral for every `d` in the different of `E` over `ℚ`. -/
lemma forall_ψf_mul_eq_one_iff {x : 𝔸f E} :
    (∀ u ∈ Ô E, ψf E (u * x) = 1) ↔
      ∀ d ∈ differentIdeal ℤ (𝓞 E), algebraMap E (𝔸f E) d * x ∈ Ô E := by
  -- Choose `a` in `E` with `x - a` integral. The left side says that `a` lies in the trace dual
  -- of `𝓞 E`, the right side that it lies in the inverse different.
  obtain ⟨a, ha⟩ : ∃ a : E, x - a ∈ Ô E := exists_sub_mem_Ô x
  have h_mem (u : 𝓞 E) : algebraMap E (𝔸f E) u ∈ Ô E := algebraMap_mem_Ô.2 (isIntegral_coe u)
  have h_trace (u : 𝓞 E) :
      ψf E (algebraMap E (𝔸f E) u * x) = Real.fourierChar (trace ℚ E (u * a)) := by
    rw [← sub_add_cancel x a, mul_add, map_add_eq_mul, ψf_eq_one_of_mem (mul_mem (h_mem u) ha),
      one_mul,
      ← map_mul, ψf_coe]
  have h_int (d : 𝓞 E) : algebraMap E (𝔸f E) d * x ∈ Ô E ↔ IsIntegral ℤ (d * a) := by
    rw [← sub_add_cancel x a, mul_add, add_mem_cancel_left (mul_mem (h_mem d) ha), ← map_mul,
      algebraMap_mem_Ô]
  calc (∀ u ∈ Ô E, ψf E (u * x) = 1)
    -- `𝓞 E` is dense in `Ô E` and `ψf` is continuous, so it is enough to test on `𝓞 E`
    _ ↔ ∀ u : 𝓞 E, ψf E (algebraMap E (𝔸f E) u * x) = 1 :=
      ⟨fun h u ↦ h _ (h_mem u), fun h ↦ Subtype.forall'.2 (denseRange_algebraMap_Ô.eq h)⟩
    _ ↔ ∀ u : 𝓞 E, ∃ n : ℤ, trace ℚ E (u * a) = n := by
      simp only [h_trace, fourierChar_eq_one_iff, ← Rat.cast_intCast (α := ℝ), Rat.cast_inj]
    _ ↔ a ∈ dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) := by
      simp [mem_dual, mul_comm a, eq_comm]
    -- the different is the inverse of the trace dual
    _ ↔ a ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹ := by
      rw [coeIdeal_differentIdeal ℤ ℚ E, inv_inv]
    _ ↔ ∀ d ∈ differentIdeal ℤ (𝓞 E), algebraMap E (𝔸f E) d * x ∈ Ô E := by
      simp [h_int, mem_inv_iff, differentIdeal_ne_bot, mul_comm a,
        IsIntegralClosure.isIntegral_iff (A := 𝓞 E)]

variable [IsTotallyComplex E] [PlaceEmbedding E]

/-! ### Norm and trace through the chosen embeddings -/

/-- For `E` totally complex, the trace of `x` is `∑ w, 2 Re (Φ w x)` over the infinite places `w`,
where `Φ w` is the chosen embedding at `w`. -/
lemma trace_eq_sum_Φ (x : E) : trace ℚ E x = ∑ w : InfinitePlace E, 2 * (Φ w x).re := by
  -- take real parts in the sum over all embeddings, which come in conjugate pairs
  have h_sum : (trace ℚ E x : ℂ) = ∑ σ : E →+* ℂ, σ x :=
    (trace_eq_sum_embeddings ℂ).trans ((RingHom.equivRatAlgHom E ℂ).sum_comp fun σ ↦ σ x).symm
  simpa [sum_embeddings_eq_sum_pairs, two_mul] using congrArg Complex.re h_sum

/-! ### The annihilator of the rational points -/

/-- For `E` totally complex, the standard additive character `stdAddChar E` of the adeles is trivial
on the diagonal image of `E`. -/
@[simp]
lemma stdAddChar_toAdele (x : E) : stdAddChar E (toAdele x) = 1 := by
  simp [trace_eq_sum_Φ, stdAddChar_eq_mul_ψf, map_neg_eq_inv, ψf_coe]

end New

/-! ## A totally complex field is its own annihilator in its adeles, also for matrices -/

/-!
## Strong approximation for adeles and density of E at infinity

* `New.Exchange.idemAdele`: the idempotent adele that is `1` at the finite places in `S` and `0`
  elsewhere.
-/

/-! ## Strong approximation for adelic matrices -/

/-!
## One-sided Poisson summation on the adeles

The main result is `New.IsDualFamily.sum_le_of_fourier`: a finite sum of a non-negative integrable
function over rational points is at most any bound for the finite sums of the absolute values of its
Fourier transform over `E`. Only lower semicontinuity at these points is needed. The proof smooths
the function by a bump on the compact quotient of the adeles by `E` (`New.ratAdeles`) and applies
Fourier inversion there, with the standard character `New.stdAddChar`.
-/

/-!
## The inverse different in self-adjoint adeles is compact and open

`New.selfAdjointCodifferent E M` is the group of self-adjoint finite adeles `z` (those with
`z̄ = z`) for which `M z` lies in the inverse different. For `M = 1` it normalises the Haar measure
on the self-adjoint finite adeles.
-/

section Codifferent

open _root_.NumberField _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- The additive group of self-adjoint (conjugation-invariant) finite adeles `z` of `E` with
`ψf E (M * z * x) = 1` for all integral finite adeles `x ∈ Ô E`, that is, with `M * z` in the
inverse different. Here `ψf E` is the finite part of the standard additive character. -/
def New.selfAdjointCodifferent (M : 𝔸f E) : AddSubgroup (selfAdjoint (𝔸f E)) where
  carrier := {z : selfAdjoint (𝔸f E) | ∀ x ∈ Ô E, ψf E (M * z * x) = 1}
  add_mem' := by simp +contextual [mul_add, add_mul, map_add_eq_mul]
  zero_mem' := by simp
  neg_mem' := by simp +contextual [map_neg_eq_inv]

/-- For a CM field `E` and a finite adele `M`, the group `selfAdjointCodifferent E M` of
self-adjoint finite adeles `z` with `M * z` in the inverse different is open in the self-adjoint
finite adeles. -/
lemma New.isOpen_selfAdjointCodifferent (M : 𝔸f E) : (selfAdjointCodifferent E M).IsOpen := by
  -- the subgroup contains an open neighbourhood `U` of `0`
  let U : Set (selfAdjoint (𝔸f E)) := {z : selfAdjoint (𝔸f E) | M * z ∈ Ô E}
  have hU_open : IsOpen U := isOpen_Ô.preimage (by fun_prop)
  have hU_zero : 0 ∈ U := by simp [U]
  have hU_sub : U ⊆ selfAdjointCodifferent E M := fun z hz x hx ↦ ψf_eq_one_of_mem (mul_mem hz hx)
  exact isOpen_of_zero_mem_interior _ (mem_interior.2 ⟨U, hU_sub, hU_open, hU_zero⟩)

/-- For a CM field `E` and an invertible finite adele `M`, the group `selfAdjointCodifferent E M` of
self-adjoint finite adeles `z` with `M * z` in the inverse different is compact. -/
lemma New.isCompact_selfAdjointCodifferent {M : 𝔸f E} (hM : IsUnit M) :
    IsCompact (selfAdjointCodifferent E M : Set (selfAdjoint (𝔸f E))) := by
  -- The subgroup is open, hence closed, and lies in the compact set of `z` with `d M z ∈ Ô E`,
  -- where `d` is the norm of the different, a nonzero natural number that lies in the different.
  let d : ℕ := absNorm (differentIdeal ℤ (𝓞 E))
  have h_unit : IsUnit (d * M) :=
    (isUnit_natCast_finAdele (mt absNorm_eq_zero_iff.1 differentIdeal_ne_bot)).mul hM
  have h_compact : IsCompact {z : selfAdjoint (𝔸f E) | h_unit.unit • (z : 𝔸f E) ∈ Ô E} :=
    (isCompact_Ô.preimage_smul h_unit.unit).preimage_val
  refine h_compact.of_isClosed_subset (isClosed_of_isOpen _ (isOpen_selfAdjointCodifferent E M))
    fun z hz ↦ ?_
  -- By duality (`forall_ψf_mul_eq_one_iff`) every element of the different makes `M z` integral.
  have h_dual (u : 𝔸f E) (hu : u ∈ Ô E) : ψf E (u * (M * z)) = 1 := by rw [mul_comm, hz u hu]
  simpa [d, mul_assoc] using forall_ψf_mul_eq_one_iff.1 h_dual _ (absNorm_mem _)

/-- The Haar measure on the self-adjoint finite adeles that gives `New.selfAdjointCodifferent E 1`
mass one. -/
noncomputable instance instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint : MeasureSpace (selfAdjoint (𝔸f E)) where
  volume := addHaarMeasure ⟨⟨selfAdjointCodifferent E 1,
    isCompact_selfAdjointCodifferent E isUnit_one⟩,
    by simp [(isOpen_selfAdjointCodifferent E 1).interior_eq]⟩

/-- The group `selfAdjointCodifferent E 1` of self-adjoint finite adeles in the inverse different
has volume one. -/
@[simp]
lemma New.volume_selfAdjointCodifferent_one :
    volume (selfAdjointCodifferent E 1 : Set (selfAdjoint (𝔸f E))) = 1 :=
  addHaarMeasure_self

end Codifferent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.GaloisDefs
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

variable {Ω} (A : ValuationSubring Ω)

/-- For a valuation subring A of Ω and x in K, the value of the image of x in Ω under the
multiplicative valuation attached to A. -/
abbrev valuationVia (x : K) : A.ValueGroup := A (algebraMap K Ω x)

variable {Γ K} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-- The ℤ-linear representation of Γ on Ω^× (written additively) coming from the action of Γ on
the field Ω by ring automorphisms. -/
def unitsRep : Representation ℤ Γ (DiscreteUnits Ω) :=
  letI : MulDistribMulAction Γ Ωˣ := mulDistribMulActionRight
  Representation.ofMulDistribMulAction Γ Ωˣ

/-! ### Frobenius elements, places and inertia -/

/-- The valuation subring `A` of `Ω` lies over the nonzero prime `v` of the ring of integers `𝓞 K`:
an element of `𝓞 K` is in the maximal ideal of `A` exactly when it lies in `v`. -/
def IsPlaceOver : Prop := ∀ x : 𝓞 K, A.valuation (algebraMap K Ω x) < 1 ↔ x ∈ v.asIdeal

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

/-- The continuous 1-cocycles of `ρ`: the `R`-submodule of continuous `f : G → M` with
`f (g * h) = f g + ρ g (f h)`. -/
def Z1 : Submodule R (G → M) :=
  Submodule.mk (R := R)
    { carrier := {f : G → M | Continuous f ∧ ∀ g h : G, f (g * h) = f g + ρ g (f h)}
      add_mem' := fun ⟨hf, hf_mul⟩ ⟨hf', hf'_mul⟩ ↦
        ⟨hf.add hf', by simp [hf_mul, hf'_mul, add_add_add_comm]⟩
      zero_mem' := ⟨continuous_zero, by simp⟩ }
    fun c f ⟨hf, hf_mul⟩ ↦ ⟨hf.const_smul c, by simp [hf_mul]⟩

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

/-- `ℚ/ℤ` carries the discrete topology. -/
instance instTopologicalSpaceQZ : TopologicalSpace QZ := ⊥

instance instDiscreteTopologyQZ : DiscreteTopology QZ := ⟨rfl⟩

variable {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)

variable (G) in
/-- Continuous characters `G → ℚ/ℤ`: the continuous 1-cocycles for the trivial action. -/
abbrev QZChar : Submodule ℤ (G → QZ) := Z1 (Representation.trivial ℤ G QZ)

/-- A continuous character `χ : G → ℚ/ℤ` turns products into sums. -/
lemma QZChar.apply_mul (χ : QZChar G) (g h : G) :
    (χ : G → QZ) (g * h) = (χ : G → QZ) g + (χ : G → QZ) h := by
  simpa using χ.prop.right g h

end New

end CyclicClass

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

variable (Ω) (χ : QZChar Γ)

/-! ### Characters as homomorphisms -/

/-- A continuous character `χ : Γ → ℚ/ℤ` as a group homomorphism to `ℚ/ℤ` written
multiplicatively. -/
def QZChar.toHom : Γ →* Multiplicative QZ :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd ((χ : Γ → QZ) g)) (by simp [QZChar.apply_mul])

/-- The kernel of a continuous character `χ : Γ → ℚ/ℤ`, as a subgroup of `Γ`. -/
abbrev QZChar.ker : Subgroup Γ := (toHom χ).ker

/-- `QZChar.toHom χ` sends `g` to `χ g`, written multiplicatively. -/
lemma QZChar.toHom_apply (g : Γ) : toHom χ g = Multiplicative.ofAdd ((χ : Γ → QZ) g) := rfl

/-- An element `g` lies in the kernel of the character `χ` exactly when `χ g = 0`. -/
lemma QZChar.mem_ker_iff {g : Γ} : g ∈ QZChar.ker χ ↔ (χ : Γ → QZ) g = 0 := by
  rw [QZChar.ker, MonoidHom.mem_ker, toHom_apply, ofAdd_eq_one]

/-- The kernel of a continuous character `χ : Γ → ℚ/ℤ` is closed in `Γ`. -/
lemma QZChar.isClosed_ker : IsClosed (QZChar.ker χ : Set Γ) := by
  have h_ker : (QZChar.ker χ : Set Γ) = (χ : Γ → QZ) ⁻¹' {0} :=
    Set.ext fun g ↦ QZChar.mem_ker_iff χ
  rw [h_ker]
  exact (isClosed_discrete {0}).preimage χ.prop.left

/-- The homomorphism induced by the continuous character `χ` on the topological abelianisation of
`Γ`, with values in `ℚ/ℤ` written multiplicatively. -/
def QZChar.abelianLift [IsTopologicalGroup Γ] (χ : QZChar Γ) :
    TopologicalAbelianization Γ →* Multiplicative QZ :=
  -- the kernel is closed and contains the commutators
  QuotientGroup.lift (commutator Γ).topologicalClosure (toHom χ)
    (closure_minimal (Abelianization.commutator_subset_ker (toHom χ)) (QZChar.isClosed_ker χ))

variable (Γ)

/-- The homomorphism from `Kˣ` to the `Γ`-invariants of `Ωˣ` (both written additively) induced by
the map `K → Ω`. -/
def DiscreteUnits.ofBase [SMulCommClass Γ K Ω] :
    Additive Kˣ →+ (unitsRep (Γ := Γ) (Ω := Ω)).invariants :=
  (map (algebraMap K Ω)).toAdditive.codRestrict unitsRep.invariants
    fun x g ↦ _root_.Units.ext (smul_algebraMap g (x.toMul : K))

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
-- module Solutions.GRHReadable.Lib.General.Groups.ProfiniteCharacters
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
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

open _root_.Nat _root_.Function _root_.QuotientAddGroup _root_.AddCircle _root_.CharacterModule _root_.ZMod _root_.NeZero _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.AddMonoid

variable {n : ℕ}
  {G H A B W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Monoid H]
  [TopologicalSpace H] [ContinuousMul H] [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]

open _root_.Continuous in
/-- A homomorphism from a topological group to a topological monoid is continuous as soon as its
kernel is open. -/
lemma Continuous.of_isOpen_ker (f : G →* H) (h_open : f.ker.IsOpen) : Continuous f :=
  continuous_of_tendsto_nhds_one f (tendsto_nhds_of_eventually_eq (h_open.mem_nhds f.map_one))


namespace New.QZ

/-- For `n` positive, the class of `1 / n` in `ℚ/ℤ` has order `n`. -/
lemma addOrderOf_mk_inv (hn : 0 < n) : addOrderOf (mk (n : ℚ)⁻¹) = n := by
  rw [← one_div]
  exact addOrderOf_period_div hn

/-- An element of an abelian group that is killed by every homomorphism to `ℚ/ℤ` is zero. -/
lemma eq_zero_of_forall_hom_eq_zero {a : A} (h_eval : ∀ u : A →+ QZ, u a = 0) : a = 0 :=
  eq_zero_of_character_apply h_eval

/-! ### The embedding of `ZMod n` -/

/-- For `n` nonzero, the additive homomorphism `ℤ/n → ℚ/ℤ` sending the class of `k` to the class
of `k / n`. -/
def ofZMod (n : ℕ) [NeZero n] : ZMod n →+ QZ :=
  ZMod.lift n ⟨zmultiplesHom QZ (mk (n : ℚ)⁻¹), int.divByNat_self n⟩

variable [NeZero n]

/-- The embedding `ofZMod n` sends a residue `b` to the class in `ℚ/ℤ` of `b.val / n`, where
`b.val` is the representative of `b` below `n`. -/
lemma ofZMod_apply (b : ZMod n) : ofZMod n b = mk (b.val / n) := by
  change (b.cast : ℤ) • mk (n : ℚ)⁻¹ = mk (b.val / n)
  simp [← map_zsmul, div_eq_mul_inv]

@[simp]
lemma ofZMod_injective : Injective (ofZMod n) := by
  rw [ofZMod, lift_injective]
  refine fun k hk ↦ (intCast_zmod_eq_zero_iff_dvd k n).2 ?_
  -- An integer `k` kills the class of `1 / n` only if the order `n` of this class divides `k`.
  change k • mk (n : ℚ)⁻¹ = 0 at hk
  rwa [← addOrderOf_dvd_iff_zsmul_eq_zero, addOrderOf_mk_inv (pos n)] at hk

/-- An element of `ℚ/ℤ` killed by `n` is in the image of the embedding `ofZMod n` of `ℤ/n`. -/
lemma exists_ofZMod {a : QZ} (ha : n • a = 0) : ∃ b : ZMod n, ofZMod n b = a := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, m < n ∧ mk (m / n * 1) = a :=
    (AddCircle.nsmul_eq_zero_iff (pos n)).1 ha
  exact ⟨m, by simp [ofZMod_apply, mod_eq_of_lt hm]⟩

/-- If `A` is killed by `n`, composing with `New.QZ.ofZMod n` is a bijection from the
homomorphisms `A →+ ZMod n` to the homomorphisms `A →+ ℚ/ℤ`. -/
lemma bijective_ofZMod_comp (h_exp : ∀ a : A, n • a = 0) :
    Bijective ((ofZMod n).comp (M := A)) := by
  refine ⟨fun g g' h ↦ (cancel_left ofZMod_injective).1 h, fun f ↦ ?_⟩
  -- Each value `f a` is killed by `n`, so it is `ofZMod n (g a)` for some `g a`.
  have h_lift (a : A) : ∃ b : ZMod n, ofZMod n b = f a :=
    exists_ofZMod (by rw [← map_nsmul, h_exp, map_zero])
  choose g hg using h_lift
  -- `g` is additive because `ofZMod n` is injective.
  have h_add (a b : A) : g (a + b) = g a + g b := ofZMod_injective (by simp [hg])
  exact ⟨.mk' g h_add, ext hg⟩

end New.QZ namespace New

variable (A) [Finite A]

/-! ### Duals of finite abelian groups -/

/-- A finite abelian group `A` has exactly `#A` homomorphisms to `ℚ/ℤ`: its Pontryagin dual has
the same order as `A`. -/
@[simp]
lemma card_hom_QZ : Nat.card (A →+ QZ) = Nat.card A := by
  -- With `n` the exponent of `A`, homomorphisms to `QZ` are homomorphisms to `ZMod n`; written
  -- multiplicatively, this cyclic group has enough `n`-th roots of unity for the duality theorem.
  let n : ℕ := AddMonoid.exponent A
  let M : Type := Multiplicative (ZMod n)
  let e₁ : (A →+ ZMod n) ≃ (A →+ QZ) :=
    .ofBijective _ (QZ.bijective_ofZMod_comp AddMonoid.exponent_nsmul_eq_zero)
  let e : (A →+ QZ) ≃ (Multiplicative A →* Mˣ) :=
    (e₁.symm.trans toMultiplicative).trans toUnits.monoidHomCongrRightEquiv
  have h_prim : IsPrimitiveRoot (Multiplicative.ofAdd 1 : M) n := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  -- The roots of unity correspond under `toUnits` to a subgroup of the cyclic group `M`.
  have h_roots : HasEnoughRootsOfUnity M (Monoid.exponent (Multiplicative A)) := by
    rw [Monoid.exponent_multiplicative]
    exact { prim := ⟨.ofAdd 1, h_prim⟩,
            cyc := (toUnits.symm.subgroupMap (rootsOfUnity n M)).isCyclic.2 inferInstance }
  exact (card_congr e).trans (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (hM := h_roots))

end New

end RatModInt

/-! ## Characters of a profinite group and its abelianisation -/

namespace New

open _root_.Nat _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fact _root_.QuotientGroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.GRHReadable.New.QZ _root_.DFunLike

variable {G C : Type*} [Group G] [CommGroup C] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [instance] isClosed_topologicalClosure

namespace QZChar

omit [IsTopologicalGroup G] in
lemma continuous_val (χ : QZChar G) : Continuous χ.val :=
  χ.prop.1

@[simp]
theorem abelianLift_mk (χ : QZChar G) (g : G) :
    abelianLift χ g = Multiplicative.ofAdd (χ.val g) := rfl

@[fun_prop]
lemma continuous_abelianLift (χ : QZChar G) : Continuous (abelianLift χ) :=
  (continuous_val χ).quotient_lift _

omit [IsTopologicalGroup G] in
/-- Let `G` be a nonarchimedean group and `f : G →* C` a homomorphism to a commutative group
with closed kernel. If `σ` is not in the kernel, some continuous character of `G` vanishes on
the kernel but not at `σ`. -/
lemma exists_apply_ne_zero_of_notMem_ker [NonarchimedeanGroup G] (f : G →* C) (σ : G)
    (hf : IsClosed (f.ker : Set G)) (hσ : σ ∉ f.ker) :
    ∃ χ : QZChar G, (∀ g ∈ f.ker, χ.val g = 0) ∧ χ.val σ ≠ 0 := by
  -- An open subgroup `V` with `σ * V` disjoint from the closed set `f.ker`.
  obtain ⟨V, hV⟩ : ∃ V : OpenSubgroup G, (V : Set G) ⊆ (fun g ↦ σ * g) ⁻¹' (f.ker : Set G)ᶜ :=
    NonarchimedeanGroup.is_nonarchimedean _ ((map_mul_left_nhds_one σ).le (hf.compl_mem_nhds hσ))
  -- So `f σ` is not in `f V`, and a homomorphism `u` from `C ⧸ f V` to `QZ` detects it.
  let π : C →* C ⧸ V.map f := mk' (V.map f)
  have h_ne : Additive.ofMul (π (f σ)) ≠ 0 := by
    intro h_zero
    obtain ⟨g, hg, hfg⟩ : ∃ g ∈ V, f g = f σ := (QuotientGroup.eq_one_iff (f σ)).1 h_zero
    exact hV (V.inv_mem hg) (by simp [hfg] : σ * g⁻¹ ∈ f.ker)
  obtain ⟨u, hu⟩ : ∃ u : Additive (C ⧸ V.map f) →+ QZ, u (.ofMul (π (f σ))) ≠ 0 :=
    not_forall.1 (mt eq_zero_of_forall_hom_eq_zero h_ne)
  -- Pulled back to `G`, the map `u` kills `V`, hence is continuous.
  let ψ : G →* Multiplicative QZ := (u.toMultiplicativeRight.comp π).comp f
  have h_le : V.toSubgroup ≤ ψ.ker := by
    intro g hg
    have h_one : π (f g) = 1 := (QuotientGroup.eq_one_iff (f g)).2 (mem_map_of_mem f hg)
    simp [ψ, h_one]
  have h_cont : Continuous ψ := .of_isOpen_ker ψ (isOpen_mono h_le V.isOpen)
  let χ : QZChar G := ⟨fun g ↦ (ψ g).toAdd, continuous_toAdd.comp h_cont, by simp⟩
  have χ_apply (g : G) : χ.val g = u (.ofMul (π (f g))) := rfl
  exact ⟨χ, fun g hg ↦ by simp [χ_apply, mem_ker.1 hg], by rwa [χ_apply]⟩

variable [CompactSpace G]

variable [TotallyDisconnectedSpace G]

instance instNonarchimedeanGroup : NonarchimedeanGroup G where
  -- The clopen neighbourhoods of `1` form a basis, and each of them contains an open subgroup.
  is_nonarchimedean U hU := by
    obtain ⟨W, ⟨h_one, h_clopen⟩, hWU⟩ := (nhds_basis_clopen (1 : G)).mem_iff.1 hU
    obtain ⟨V, hVW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one h_clopen h_one
    exact ⟨V, hVW.trans hWU⟩

/-! ### Duality for profinite groups -/

/-- Let `G` be profinite and `H` a closed subgroup of its topological abelianisation. An element
`σ` of the abelianisation lies in `H` if it is killed by every character `χ : G → ℚ/ℤ` that kills
`H`; here `abelianLift χ` is the map induced by `χ` on the abelianisation. -/
lemma mem_of_forall_abelianLift {H : Subgroup (TopologicalAbelianization G)}
    (hH : IsClosed H.carrier) (σ : TopologicalAbelianization G)
    (hσ : ∀ χ : QZChar G, (∀ g ∈ H, abelianLift χ g = 1) → abelianLift χ σ = 1) :
    σ ∈ H := by
  -- Apply `exists_apply_ne_zero_of_notMem_ker` to the projection of `G` to the quotient of its
  -- abelianisation by `H`.
  let π : G →* TopologicalAbelianization G ⧸ H :=
    (mk' H).comp (mk' (_root_.commutator G).topologicalClosure)
  have mem_ker_π (g : G) : g ∈ π.ker ↔ (g : TopologicalAbelianization G) ∈ H :=
    QuotientGroup.eq_one_iff _
  have h_closed : IsClosed (π.ker : Set G) := by
    convert hH.preimage continuous_mk
    exact Set.ext mem_ker_π
  obtain ⟨τ, rfl⟩ := mk_surjective σ
  by_contra h_notMem
  obtain ⟨χ, hχ, h_ne⟩ : ∃ χ : QZChar G, (∀ g ∈ π.ker, χ.val g = 0) ∧ χ.val τ ≠ 0 :=
    exists_apply_ne_zero_of_notMem_ker π τ h_closed (mt (mem_ker_π τ).1 h_notMem)
  have h_kills : ∀ g ∈ H, abelianLift χ g = 1 := forall_mk.2 fun g hg ↦ by
    rw [abelianLift_mk, hχ g ((mem_ker_π g).2 hg), ofAdd_zero]
  exact h_ne (by simpa using hσ χ h_kills)

/-- For a profinite group `G`, two elements of the topological abelianisation are equal if the
map `abelianLift χ` induced by each character `χ : G → ℚ/ℤ` takes the same value on them. -/
@[ext]
lemma abelianization_ext {g g' : TopologicalAbelianization G}
    (h_lift : ∀ χ : QZChar G, abelianLift χ g = abelianLift χ g') :
    g = g' := by
  -- The abelianisation is the quotient by a closed subgroup, so its trivial subgroup is closed.
  refine eq_of_div_eq_one (mem_bot.1
    (mem_of_forall_abelianLift isClosed_singleton (g / g') fun χ _ ↦ ?_))
  rw [map_div, h_lift χ, div_self']

end QZChar

end New

/-! ## Extension of homomorphisms into a divisible group -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.BesselGroups
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

/-- The unitary group of the form `New.Shape.Form.splitGram T` on the whole space: the invertible
matrices that preserve this Gram matrix. -/
abbrev Shape.Form.G : Subgroup (GL 𝔰.BesselIndex R) := U T.splitGram

variable {T}

/-! ### The Bessel groups, Levi and parahoric subgroups -/

/-- The Bessel unipotent group 𝖴: the isometries of `New.Shape.Form.splitGram T` that are block
upper unitriangular for the levels `New.BesselIndex.level`, so that their middle diagonal block
is the identity. -/
def Shape.Form.besselU : Subgroup T.G := (unitriangular BesselIndex.level R).subgroupOf T.G

/-- The fixer of the frame in the unitary group: the elements that fix each of its vectors. -/
def Shape.Form.besselFixer : Subgroup T.G :=
  (agreeWithOneOn (fun _ j : 𝔰.BesselIndex ↦ j ∈ Set.range 𝔰.besselFrame) R
    fun _ _ _ hj ↦ Or.inr hj).subgroupOf T.G

/-- The elements of the Bessel unipotent group 𝖴 that fix each vector of the frame. -/
def Shape.Form.besselU0 : Subgroup T.G := T.besselU ⊓ T.besselFixer

export Shape (besselFrame middleGram)

export Shape.Form (splitGram frameGram besselU besselFixer besselU0)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

/-- For all `a b : A` there is an idempotent `e` of `R` such that `a` and `b` are `R`-multiples of
`(1 - e) a + e b`. For a valuation ring take `e = 0` or `e = 1`. -/
abbrev IsValuationPair : Prop :=
  ∀ a b : A, ∃ e : R, e.val * e = e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b))

end New

/-! ## Smith normal form over valuation pairs -/

/-!
## The inverse transpose and Gelfand's condition for GL_n at a place

The automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`, written `transposeGL g⁻¹` (here `transposeGL g` is the
transpose `gᵀ` as an element of `GL n R`), preserves `GL n O`. When `O` satisfies
`New.IsValuationPair`, it sends `g⁻¹` into the double coset `GL n O * g * GL n O`. This is Gelfand's
condition for `K = GL n O`, where `O` is a valuation subring of a field.
-/

namespace New

open _root_.QuotientGroup _root_.GRHReadable.Matrix _root_.Matrix _root_.Units

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {O : Subring R}

/-- The automorphism g ↦ (gᵀ)⁻¹ of the group GL_n(R). -/
noncomputable def invTransposeGL : GL n R ≃* GL n R :=
  ⟨Equiv.mk (fun g ↦ transposeGL g⁻¹) (fun g ↦ transposeGL g⁻¹), by simp [← val_inj]⟩

lemma transposeGL_mem_intGL_iff (k : GL n R) : transposeGL k ∈ intGL n O ↔ k ∈ intGL n O := by
  rw [mem_intGL, mem_intGL]
  exact and_congr forall_comm forall_comm

lemma invTransposeGL_apply (g : GL n R) : invTransposeGL g = transposeGL g⁻¹ := rfl

@[simp]
lemma invTransposeGL_mem_intGL (k : GL n R) : invTransposeGL k ∈ intGL n O ↔ k ∈ intGL n O := by
  rw [invTransposeGL_apply, transposeGL_mem_intGL_iff, inv_mem_iff]

/-! ### Gelfand's trick -/

end New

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

variable [Fintype n]

variable [DecidableEq n] (R M) (g : Aˣ) [StarRing A] [TopologicalSpace A]

/-- The subring R is stable under the involution of A. -/
class IsStarStable : Prop where
  /-- The conjugate of an element of `R` lies in `R`. -/
  star_mem {a : A} : a ∈ R → star a ∈ R

/-! ### Adelic pairs, indices, lattices and levels -/

/-- The properties of the pair Ô ⊂ 𝔸_f abstracted to R ⊂ A: R is open, compact and stable under
conjugation, locally a valuation ring, contains a skew element i with −i·i = 1 and an element of
trace 1, and −1 is a norm from R. -/
class IsAdelic (R : outParam (Subring A)) : Prop extends IsStarStable R where
  /-- `R` is open and compact in `A`. -/
  isOpen_isCompact : IsOpen (R : Set A) ∧ IsCompact (R : Set A)
  /-- Any two elements `a`, `b` of `A` are `R`-multiples of `(1 - e) * a + e * b` for some
  idempotent `e` of `R`, as in a product of valuation rings. -/
  isValuationPair : IsValuationPair R
  /-- Some `i ∈ R` has `-i * i = 1` and `star i = -i`, and some `τ ∈ R` has `τ + star τ = 1`. -/
  exists_skew_unit : ∃ i ∈ R, ∃ τ ∈ R, -i * i = 1 ∧ star i = -i ∧ τ + star τ = 1
  /-- `-1` is the norm `star c * c` of some `c ∈ R`. -/
  exists_norm_neg_one : ∃ c ∈ R, star c * c = -1

/-- The matrix J is hermitian and invertible. -/
class Floors.IsHermitianUnit (J : Matrix n n A) : Prop where
  /-- `J` is hermitian. -/
  conjTranspose_eq : Jᴴ = J
  /-- `J` is invertible. -/
  isUnit : IsUnit J

end New

end AdelicRingDefs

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
-- module Solutions.GRHReadable.Lib.General.Measure.HaarModulus
attribute [-instance] _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pushforward of Haar measures, the modulus of GL_n and the generalised index

This file compares Haar measures under pushforward and computes the factors by which maps scale
them. Mathlib's `distribHaarChar A g` is the factor by which `g` scales Haar measure on the additive
group `A`. For a unit `a`, `New.genIndex a` is the inverse of this factor for multiplication by `a`.
For a pair `R ⊆ A` with `New.IsAdelic R`, the indices of column lattices are expressed through
`genIndex` of determinants.

## Main definitions and results

* `New.measure_smul_map_restrict_eq_smul_inv`: the pushforward under a homomorphism of a
  bi-invariant measure restricted to a set `O`, compared with a left invariant measure on the
  target. The condition on `O` is `New.HasStableLifts`.
* `New.inv_distribHaarChar_eq_relIndex_div`: the inverse of the scaling factor is a ratio of
  relative indices of compact open subgroups.
* `New.genIndex`: the generalised index of `a : R`, for a unit the inverse of the factor by which
  `a` scales Haar measure on `R`, and `0` otherwise. Let `O` be a compact open subring and `a ∈ O`
  a unit of `R`. Then it is the cardinality of `O / a O` (`New.genIndex_eq_card`).
* `New.inv_distribHaarChar_GL_eq_genIndex_det`: `g : GL n R` scales Haar measure on `n → R` as
  `det g` does on `R`, if `R` has a compact open subring with the property `New.IsValuationPair`.
* `New.submoduleIndex_colLattice_div`: the ratio of the two indices between the column lattice of
  an invertible matrix and the standard lattice is `genIndex` of the determinant.
* `New.submoduleIndex_colLattice_intVectors`: if the matrix has entries in `R`, the index of its
  column lattice in the standard lattice is `genIndex` of the determinant.

Notions from other files:
* `New.IsValuationPair O`: any two elements `a`, `b` of the ambient ring are `O`-multiples of
  `(1 - e) a + e b` for some idempotent `e` of the subring `O`.
* `New.IsAdelic R`: the subring `R` of `A` is open, compact, stable under `star` and satisfies
  `New.IsValuationPair`, with further properties that are not used here.
-/

/-!
## Units along non-unital ring maps and invertible matrices from spanning sets

`New.unitsMapNonUnital` maps units along a ring map that need not preserve 1.
`New.exists_GL_col_mem_of_span` picks the columns of an invertible matrix from a spanning set.
-/

section NonUnitalUnits

/-- For a ring homomorphism `f : K → R` that need not preserve `1`, the homomorphism of unit groups
`x ↦ 1 + f (x - 1)`. -/
@[simps! apply_val]
def New.unitsMapNonUnital {K R : Type*} [Ring K] [Ring R] (f : K →ₙ+* R) : Kˣ →* Rˣ :=
  Units.map
    { toFun (x : K) := 1 + f (x - 1)
      map_one' := by simp
      -- with `a = x - 1` and `b = y - 1`: `(1 + f a) (1 + f b) = 1 + f (a + b + a b)`
      map_mul' := by noncomm_ring [← map_mul, ← map_add, implies_true] }

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Basis _root_.Module.Basis _root_.Submodule

end NonUnitalUnits

/-! ## Haar pushforwards and the modulus of a matrix -/

section HaarModulus

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Set _root_.Pointwise _root_.ENNReal _root_.Function _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup

namespace New

section Invariant

variable {Z G : Type _} [Group Z] [MeasurableSpace Z] [MeasurableMul Z]

/-- Let `ζ` be a right invariant measure on a group `Z`. If `E` is empty or some right translate of
`E` lies in `K`, then `ζ E ≤ ζ K`. -/
@[to_additive]
lemma measure_le_of_div_mem {ζ : Measure Z} [IsMulRightInvariant ζ] {E K : Set Z}
    (h_transl : ∀ y ∈ E, ∃ g : Z, ∀ z ∈ E, z / g ∈ K) : ζ E ≤ ζ K := by
  obtain rfl | ⟨y, hy⟩ := E.eq_empty_or_nonempty
  · simp
  obtain ⟨g, hg⟩ := h_transl y hy
  calc ζ E ≤ ζ ((fun z : Z ↦ z / g) ⁻¹' K) := measure_mono hg
    _ ≤ ζ K := (measurePreserving_div_right ζ g).measure_preimage_le K

variable [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- Every `h : G` has a preimage `g` under `π` whose left and right translations preserve the
set `O`. -/
@[to_additive HasAddStableLifts /-- Every `h : G` has a preimage `g` under `π` whose left and right
translations preserve the set `O`. -/]
def HasStableLifts (π : Z →* G) (O : Set Z) : Prop :=
  ∀ h : G, ∃ g : Z, π g = h ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O

/-- Let `μ` be a bi-invariant measure on `Z`, `π : Z →* G` measurable, and `O` a measurable set
preserved by the translations by suitable lifts of the elements of `G` (`New.HasStableLifts`). Then
the pushforward of `μ.restrict O` gives every two-sided translate of a measurable set `S` the
measure `μ (π ⁻¹' S ∩ O)`. -/
@[to_additive]
lemma map_restrict_apply_preimage_mul_mul (μ : Measure Z) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] {π : Z →* G} (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O)
    (h_lift : HasStableLifts π O) (a b : G) {S : Set G} (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ a * x * b) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  -- Translate by lifts `g` of `a` and `g'` of `b`, which preserve `O` and `μ`.
  obtain ⟨g, rfl, hg_left, -⟩ := h_lift a
  obtain ⟨g', rfl, -, hg'_right⟩ := h_lift b
  have h_set : π ⁻¹' ((fun x : G ↦ π g * x * π g') ⁻¹' S) ∩ O =
      (fun z : Z ↦ g * z) ⁻¹' ((fun z : Z ↦ z * g') ⁻¹' (π ⁻¹' S ∩ O)) := by
    ext z
    simp [hg_left, hg'_right]
  rw [map_apply hπ (by measurability), restrict_apply' hO, h_set, measure_preimage_mul,
    measure_preimage_mul_right]

/-- Let `μ` be a bi-invariant measure on `Z`, `π : Z →* G` measurable, and `O` a measurable set
with `New.HasStableLifts π O`. Then the pushforward of `μ.restrict O` is left invariant. -/
@[to_additive]
lemma isMulLeftInvariant_map_restrict (μ : Measure Z) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] {π : Z →* G} (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O)
    (h_lift : HasStableLifts π O) : ((μ.restrict O).map π).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun a S hS ↦ ?_
  rw [map_apply hπ hS, restrict_apply' hO]
  simpa using map_restrict_apply_preimage_mul_mul μ hπ hO h_lift a 1 hS

variable [MeasurableInv G]

/-- Let `μ` be an s-finite bi-invariant measure on `Z`, `η` an s-finite left invariant measure on
`G`, `π : Z →* G` measurable, `O` a measurable set with `New.HasStableLifts π O`, and `K`
measurable in `G`. Then `η K` times the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)`
times `η.inv`, the image of `η` under inversion. -/
@[to_additive measure_smul_map_restrict_eq_smul_neg]
lemma measure_smul_map_restrict_eq_smul_inv (μ : Measure Z) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
    (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O) (h_lift : HasStableLifts π O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv := by
  -- The pushforward `ν` is left invariant and gives all right translates of `K` the same measure.
  set ν : Measure G := (μ.restrict O).map π
  have h_left : ν.IsMulLeftInvariant := isMulLeftInvariant_map_restrict μ hπ hO h_lift
  have h_right (x : G) : ν ((fun z : G ↦ z * x) ⁻¹' K) = μ (π ⁻¹' K ∩ O) := by
    simpa using map_restrict_apply_preimage_mul_mul μ hπ hO h_lift 1 x hK
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_int : η K * ∫⁻ y, f y ∂ν = ∫⁻ x, ν ((fun z : G ↦ z * x) ⁻¹' K) * f x⁻¹ ∂η :=
    measure_mul_lintegral_eq η ν hK f hf
  simpa (disch := fun_prop) [Measure.inv, lintegral_map, h_right] using h_int

/-- Let `μ` be an s-finite bi-invariant measure on `Z`, `η` an s-finite left invariant measure on
`G`, `π : Z →* G` measurable, `O` a measurable set with `New.HasStableLifts π O`, and `K`
measurable in `G`. Then `μ (π ⁻¹' K ∩ O)` times `η.inv`, the image of `η` under inversion, is left
invariant. -/
@[to_additive isAddLeftInvariant_measure_smul_neg]
lemma isMulLeftInvariant_measure_smul_inv (μ : Measure Z) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
    (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O) (h_lift : HasStableLifts π O)
    {K : Set G} (hK : MeasurableSet K) :
    (μ (π ⁻¹' K ∩ O) • η.inv).IsMulLeftInvariant := by
  rw [← measure_smul_map_restrict_eq_smul_inv μ η hπ hO h_lift hK]
  have := isMulLeftInvariant_map_restrict μ hπ hO h_lift
  infer_instance

/-- Let `μ` be an s-finite bi-invariant measure on `Z`, `η` an s-finite left invariant measure on
`G`, `π : Z →* G` measurable, `K` measurable in `G`, and `O` a measurable set such that every
element of `G` has a preimage under `π` whose translations preserve `O` (`New.HasStableLifts`).
Then `η K` times the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)` times `η.inv`, the
image of `η` under inversion, and this measure is left invariant. -/
@[to_additive]
lemma map_restrict_haar_eq (μ : Measure Z) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
    (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O) (h_lift : HasStableLifts π O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv ∧
      (μ (π ⁻¹' K ∩ O) • η.inv).IsMulLeftInvariant :=
  ⟨measure_smul_map_restrict_eq_smul_inv μ η hπ hO h_lift hK,
    isMulLeftInvariant_measure_smul_inv μ η hπ hO h_lift hK⟩

end Invariant

section ScalingFactor

variable {A B G : Type _} [Group G] [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G A] [ContinuousConstSMul G A] [PolishSpace A]

/-- Let `G` act by continuous additive automorphisms on a locally compact Polish abelian group `A`,
and let `L` be a compact open subgroup. Then the inverse of `distribHaarChar A g`, the factor by
which `g` scales Haar measure, is `[L : gL ∩ L] / [gL : gL ∩ L]`. -/
lemma inv_distribHaarChar_eq_relIndex_div (L : AddSubgroup A) (hL_open : _root_.IsOpen (L : Set A))
    (hL_compact : IsCompact (L : Set A)) (g : G) :
    (distribHaarChar A g : ℝ)⁻¹ = ((g • L).relIndex L : ℝ) / (L.relIndex (g • L) : ℝ) := by
  borelize A
  -- The measure of `g • L ∩ L`, times its index in `L` or in `g • L`, is the measure of that
  -- group, and `g • L` has `distribHaarChar A g` times the measure of `L`.
  have h_index {H K : AddSubgroup A} (hK : IsCompact (K : Set A)) (hH : _root_.IsOpen (H : Set A)) :
      H.relIndex K * (addHaar ((H : Set A) ∩ K)).toReal = (addHaar (K : Set A)).toReal := by
    simpa using congrArg ENNReal.toReal (relIndex_add_measure_inf hK hH addHaar)
  have h_L : (g • L).relIndex L * (addHaar (g • (L : Set A) ∩ L)).toReal =
      (addHaar (L : Set A)).toReal := h_index hL_compact (hL_open.smul g)
  have h_gL : L.relIndex (g • L) * (addHaar (g • (L : Set A) ∩ L)).toReal =
      distribHaarChar A g * (addHaar (L : Set A)).toReal := by
    simpa [← distribHaarChar_mul, inter_comm] using h_index (K := g • L) (hL_compact.smul g) hL_open
  have h_pos : 0 < (addHaar (L : Set A)).toReal :=
    toReal_pos (hL_open.measure_ne_zero addHaar ⟨0, L.zero_mem⟩) hL_compact.measure_ne_top
  -- Divide `h_L` by `h_gL`: the measures cancel.
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul (h_L.trans_ne h_pos.ne')), h_L, h_gL, mul_comm,
    div_mul_cancel_left₀ h_pos.ne']

end ScalingFactor

variable {n R : Type _} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [LocallyCompactSpace R]

/-- The generalised index of `a : R`, as a real number. For a unit `a` it is the inverse of the
factor by which multiplication by `a` scales Haar measure on `R`; for a non-unit it is `0`. -/
noncomputable def genIndex : MulChar R ℝ :=
  MulChar.ofUnitHom (NNReal.toRealHom.toMonoidHom.comp (distribHaarChar R)).toHomUnits⁻¹

lemma genIndex_eq_inv_distribHaarChar (a : Rˣ) :
    genIndex (a : R) = (distribHaarChar R a : ℝ)⁻¹ := by simp [genIndex]

/-- Let `L` be a compact open additive subgroup of `R` and `u` a unit. The generalised index
`genIndex u` is the quotient of indices `[L : uL ∩ L] / [uL : uL ∩ L]`. -/
lemma genIndex_eq_relIndex_div [PolishSpace R] (L : AddSubgroup R) (hL_open : _root_.IsOpen (L : Set R))
    (hL_compact : IsCompact (L : Set R)) (u : Rˣ) :
    genIndex (u : R) = ((u • L).relIndex L : ℝ) / (L.relIndex (u • L) : ℝ) := by
  exact (genIndex_eq_inv_distribHaarChar u).trans
    (inv_distribHaarChar_eq_relIndex_div L hL_open hL_compact u)

/-! ### The generalised index for a compact open subring -/

variable [PolishSpace R] {O : Subring R}

/-- Let `O` be a compact open subring of `R`. For `a ∈ O` that is a unit of `R`, the generalised
index `genIndex a` (the inverse of the factor by which `a` scales Haar measure on `R`) equals the
cardinality of the quotient ring of `O` by `a O`. -/
lemma genIndex_eq_card (hO_open : _root_.IsOpen (O : Set R)) (hO_compact : IsCompact (O : Set R))
    {a : R} (ha : a ∈ O) (h_unit : IsUnit a) :
    genIndex a = Nat.card (O ⧸ Ideal.span {(⟨a, ha⟩ : O)}) := by
  -- By `genIndex_eq_relIndex_div` the left side is `[O : a O ∩ O] / [a O : a O ∩ O]`.
  -- Since `a O ⊆ O`, the denominator is `1` and the numerator is the index of the ideal `(a)`.
  obtain ⟨u, rfl⟩ : ∃ u : Rˣ, u = a := h_unit
  let L : AddSubgroup R := O.toAddSubgroup
  have h_le : u • L ≤ L := by
    rintro _ ⟨r, hr, rfl⟩
    exact O.mul_mem ha hr
  have h_span : (Ideal.span {(⟨u, ha⟩ : O)}).toAddSubgroup = (u • L).addSubgroupOf L := by
    ext ⟨x, hx⟩
    suffices (∃ r ∈ O, r * u = x) ↔ ∃ r ∈ O, u * r = x by
      simpa [L, Ideal.mem_span_singleton', mem_addSubgroupOf, mem_smul_pointwise_iff_exists,
        Subtype.ext_iff, Units.smul_def]
    simp only [mul_comm]
  rw [genIndex_eq_relIndex_div L hO_open hO_compact u, relIndex_eq_one.2 h_le, Nat.cast_one,
    div_one, relIndex, ← h_span]
  exact congrArg _ (index_eq_card _)

end New

end HaarModulus

/-!
## Integral matrices, the generalised index and indices of lattices

`New.genIndex a = [R : R ∩ a R] / [a R : R ∩ a R]` for a unit `a` of `A` and a pair `R ⊆ A` with
`New.IsAdelic R`.
`New.colLattice R M` is the `R`-span of the columns of `M`. `New.submoduleIndex L L'` is the index
of `L ⊓ L'` in `L'` (`0` if infinite). `New.IsIntMatrix R M` says that `M` has entries in `R`.

* `New.one_le_genIndex`, `New.genIndex_star`: the index is at least `1` on elements of `R` that are
  units of `A`, and it is invariant under `star`.
-/

section GeneralisedIndex

open _root_.Units _root_.GRHReadable.AddSubgroup _root_.AddSubgroup
open scoped _root_.Pointwise

namespace New

variable {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Integral matrices -/

/-! ### The generalised index for an adelic pair -/

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A]

/-- Let `R ⊆ A` satisfy `New.IsAdelic`, so that `R` is compact, open and stable under `star`. Then
the generalised index `genIndex a` (the inverse of the factor by which `a` scales Haar measure on
`A`, and `0` for a non-unit) is invariant under `star`. -/
@[simp]
lemma genIndex_star [hR : IsAdelic R] (a : A) : genIndex (star a) = genIndex a := by
  obtain h_nonunit | ⟨a, rfl⟩ := em' (IsUnit a)
  · simp [genIndex.map_nonunit, h_nonunit]
  obtain ⟨h_open, h_compact⟩ := hR.isOpen_isCompact
  let L : AddSubgroup A := R.toAddSubgroup
  -- conjugation maps `star b • R` to `b • R`, and in particular fixes `R`
  let σ : RingAut A := starRingAut
  have h_map (b : Aˣ) : σ • star b • L = b • L := by
    ext x
    suffices (∃ r ∈ R, b * star r = x) ↔ ∃ r ∈ R, b * r = x by
      simpa [L, σ, mem_smul_pointwise_iff_exists, Units.smul_def]
    exact ⟨fun ⟨r, hr, h_eq⟩ ↦ ⟨star r, hR.star_mem hr, h_eq⟩,
      fun ⟨r, hr, h_eq⟩ ↦ ⟨star r, hR.star_mem hr, by rwa [star_star]⟩⟩
  have h_fix : σ • L = L := by simpa using h_map 1
  -- on units `genIndex` is a quotient of two indices, which conjugation preserves
  have h_num : (star a • L).relIndex L = (a • L).relIndex L := by
    rw [← relIndex_pointwise_smul σ, h_map, h_fix]
  have h_den : L.relIndex (star a • L) = L.relIndex (a • L) := by
    rw [← relIndex_pointwise_smul σ, h_map, h_fix]
  simp only [← coe_star, genIndex_eq_relIndex_div L h_open h_compact, h_num, h_den]

/-! ### Indices of lattices -/

end New

end GeneralisedIndex
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.Ideles
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite ideles, principal ideles and the class group; finite index of open subgroups

The finite ideles of a number field `K` are the units `(𝔸f K)ˣ` of the finite adeles. They embed in
the units of the adeles `New.𝔸 K`, the pairs of a map `NumberField.InfinitePlace K → ℂ` and a finite
adele, with component `1` at the infinite places. `New.FinPlace K` is the set of finite places, and
`New.LocField v` is the completion at `v`. The file defines principal, local and S-unit ideles and
proves their basic properties. It then relates the finite ideles to fractional ideals and the class
group, and deduces that every open subgroup containing the totally positive elements of `Kˣ` has
finite index.

## Main definitions and results

* `New.principalIdele`, `New.locIdele`, `New.ideleAt`: the principal idele of an element of `Kˣ`,
  the idele with one given component and `1` elsewhere, and the component at a place.
* `New.idelesUnitOff`: the ideles that are units outside `S`; open (`New.isOpen_idelesUnitOff`), and
  compact for `S = ∅` (`New.isCompact_idelesUnitOff_empty`).
* `New.exists_idele_divisor_hom`: the divisor map, with kernel the ideles that are units everywhere.
* `New.exists_idele_classGroup_hom`: a map to the class group whose kernel is `Kˣ` times these
  units.
* `New.exists_sup_idelesUnitOff_eq_top`: for a suitable finite `S`, every idele is a principal idele
  times a unit outside `S`.
* `New.finiteIndex_idele_subgroup_of_isOpen`: an open subgroup that contains the totally positive
  elements of `Kˣ` has finite index.

Notions from other files:
* `New.Ô K`: the integral finite adeles, whose component at every place lies in its ring of
  integers; `New.uniformizer w` is a chosen uniformiser of the completion at `w`.
* `S.unit K` (Mathlib): the `S`-units, the `x` in `Kˣ` of valuation `1` at every finite place
  outside `S`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Finite ideles: principal and local ideles, S-unit ideles, positivity

`New.mem_of_locIdele_mem` and `New.eventually_unramified` rest on
`New.exists_finset_cover_mulSupport_ideleAt`, which comes from the compactness of
`New.idelesUnitOff ∅`.
-/

section Ideles

open _root_.IsDedekindDomain _root_.Set _root_.Units _root_.IsDedekindDomain.FiniteAdeleRing

namespace New

variable {K : Type*} [Field K] [NumberField K]

/-! ### Principal ideles, local ideles, components and ideles that are units outside `S` -/

/-- The diagonal homomorphism from K^× to the finite ideles of K. -/
abbrev principalIdele : Kˣ →* (𝔸f K)ˣ := map (algebraMap K (𝔸f K)).toMonoidHom

variable (S : Set (FinPlace K)) (a : (𝔸f K)ˣ) (v : FinPlace K)

/-- The homomorphism sending x ∈ K_v^× to the finite idele with component x at v and 1
elsewhere. -/
def locIdele : (LocField v)ˣ →* (𝔸f K)ˣ := unitsMapNonUnital (singleAdele v)

/-- The homomorphism from the finite ideles of K to the units of `New.𝔸 K` sending a to (1, a), with
component 1 at every infinite place. -/
abbrev finIdeleIncl : (𝔸f K)ˣ →* (𝔸 K)ˣ :=
  map (MonoidHom.inr (NumberField.InfinitePlace K → ℂ) (𝔸f K))

/-- The homomorphism sending a finite idele to its component in K_v^×. -/
def ideleAt : (𝔸f K)ˣ →* (LocField v)ˣ := map (evalAt v).toMonoidHom

/-- The group of finite ideles of K whose components at all places outside S are units. -/
def idelesUnitOff : Subgroup (𝔸f K)ˣ := ⨅ v ∉ S, ((map Valued.v.toMonoidHom).comp (ideleAt v)).ker

@[simp]
lemma locIdele_apply_self (x : (LocField v)ˣ) : (locIdele v x).val v = x := by simp [locIdele]

@[simp]
lemma ideleAt_locIdele (x : (LocField v)ˣ) : ideleAt v (locIdele v x) = x :=
  ext (locIdele_apply_self v x)

@[fun_prop]
lemma continuous_ideleAt : Continuous (ideleAt v) := (continuous_evalAt v).units_map

/-! ### First properties: membership, openness and compactness -/

/-- A finite idele `a` is a unit at all but finitely many places. -/
lemma finite_setOf_valued_val_ne_one : {v : FinPlace K | Valued.v (a.val v) ≠ 1}.Finite :=
  unitsEquiv_finite_valued_eq_one a

/-- The ideles that are units at every place are the units of the ring of integral adeles. -/
lemma idelesUnitOff_empty : idelesUnitOff ∅ = (Ô K).units := by
  -- both sides consist of the ideles whose components are all units of the local integers
  aesop (add simp [idelesUnitOff, val_inj.symm, forall_and, Submonoid.mem_units_iff, Ô,
    HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.symm])

lemma isOpen_idelesUnitOff : (idelesUnitOff S).IsOpen := by
  -- It contains the open subgroup `idelesUnitOff ∅`, the units of `Ô K`.
  have h_le : idelesUnitOff ∅ ≤ idelesUnitOff S := biInf_mono fun v _ ↦ Set.notMem_empty v
  refine Subgroup.isOpen_mono h_le ?_
  simpa only [idelesUnitOff_empty] using Submonoid.isOpen_units isOpen_Ô

variable {S a v} {w : FinPlace K}

@[simp]
lemma locIdele_apply_of_ne (h_ne : w ≠ v) (x : (LocField v)ˣ) : (locIdele v x).val w = 1 := by
  simp_all [locIdele]

@[simp]
lemma ideleAt_locIdele_of_ne (h_ne : w ≠ v) (x : (LocField v)ˣ) : ideleAt w (locIdele v x) = 1 :=
  ext (locIdele_apply_of_ne h_ne x)

@[simp]
lemma mem_idelesUnitOff :
    a ∈ idelesUnitOff S ↔ ∀ v : FinPlace K, v ∉ S → Valued.v (a.val v) = 1 := by
  simp [idelesUnitOff, ← val_inj, ideleAt]

lemma isCompact_idelesUnitOff_empty : IsCompact (idelesUnitOff (K := K) ∅ : Set (𝔸f K)ˣ) := by
  rw [idelesUnitOff_empty]
  exact (Ô K).units_isCompact isCompact_Ô

/-! ### Approximating an idele by finitely many components -/

/-- For an open neighbourhood `U` of `1` there is a finite set `T` of places such that an idele
that is a unit everywhere and lies outside `U` has a component `≠ 1` at some place of `T`.
Equivalently, the ideles that are units everywhere and `1` on `T` lie in `U`. -/
lemma exists_finset_cover_mulSupport_ideleAt {U : Set (𝔸f K)ˣ} (hU : IsOpen U) (h_one : 1 ∈ U) :
    ∃ T : Finset (FinPlace K),
      (idelesUnitOff ∅).carrier \ U ⊆ ⋃ v ∈ T, (ideleAt v).ker.carrierᶜ := by
  -- the complement of `U` in the units is compact and avoids `1`, so finitely many of the open
  -- sets `{a | ideleAt v a ≠ 1}` cover it
  refine (isCompact_idelesUnitOff_empty.diff hU).elim_finite_subcover _
    (fun v ↦ (continuous_ideleAt v).isOpen_mulSupport) fun a ⟨_, ha_notMem⟩ ↦ ?_
  have ha_ne : a ≠ 1 := (ne_of_mem_of_not_mem h_one ha_notMem).symm
  simpa [ideleAt, ← val_inj, DFunLike.ext_iff] using ha_ne

/-- A closed subgroup H of the finite ideles contains a as soon as it contains, for every place
v, the idele with component a_v at v and 1 elsewhere. -/
lemma mem_of_locIdele_mem {H : Subgroup (𝔸f K)ˣ} (hH : IsClosed H.carrier)
    (ha : ∀ v : FinPlace K, locIdele v (ideleAt v a) ∈ H) : a ∈ H := by
  classical
  -- If `a ∉ H`, the set `a⁻¹ Hᶜ` is an open neighbourhood of `1`. It contains `a⁻¹ b`, where
  -- `b ∈ H` is the product of the components of `a` at enough places; this says `b ∉ H`.
  by_contra ha_notMem
  -- An idele that is a unit everywhere and `1` at the places of `T` lies in `a⁻¹ Hᶜ`.
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinPlace K),
      (idelesUnitOff ∅).carrier \ (fun x ↦ a⁻¹ * x) '' H.carrierᶜ ⊆
        ⋃ v ∈ T, (⇑(ideleAt v)).mulSupport :=
    exists_finset_cover_mulSupport_ideleAt (isOpenMap_mul_left a⁻¹ _ hH.isOpen_compl)
      ⟨a, ha_notMem, inv_mul_cancel a⟩
  -- Enlarge `T` by the places where `a` is not a unit.
  set T' : Finset (FinPlace K) := T ∪ (finite_setOf_valued_val_ne_one a).toFinset with hT'
  set b : (𝔸f K)ˣ := ∏ v ∈ T', locIdele v (ideleAt v a) with hb
  have hb_mem : b ∈ H := prod_mem fun v _ ↦ ha v
  have hb_at (w : FinPlace K) : ideleAt w b = if w ∈ T' then ideleAt w a else 1 := by
    rw [hb, map_prod, Finset.prod_eq_ite _ fun v _ hv ↦ ideleAt_locIdele_of_ne hv.symm _]
    simp
  -- `a⁻¹ b` is `1` on `T'` and equals `a⁻¹`, a unit, elsewhere.
  have h_unit : a⁻¹ * b ∈ idelesUnitOff ∅ := by aesop (add simp [idelesUnitOff, hb_at, hT'])
  have h_notMem : a⁻¹ * b ∉ (fun x ↦ a⁻¹ * x) '' H.carrierᶜ := by simpa using hb_mem
  obtain ⟨v, hv, hv_ne⟩ : ∃ v ∈ T, ideleAt v (a⁻¹ * b) ≠ 1 := by simpa using hT ⟨h_unit, h_notMem⟩
  have h_one : ideleAt v (a⁻¹ * b) = 1 := by simp [hb_at, hT', hv]
  exact hv_ne h_one

/-! ### Totally positive elements -/

end New

end Ideles

/-!
## Ideles, fractional ideals and the class group

Here `v` is `Valued.v`, the multiplicative valuation of a completion, so the order of an element
at a place is `-log (v _)`.
-/

section IdeleClasses

open _root_.NumberField _root_.IsDedekindDomain _root_.FractionalIdeal _root_.WithZero _root_.GRHReadable.Subgroup _root_.Subgroup _root_.ClassGroup _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.Function _root_.Units _root_.NumberField.Units _root_.IsDedekindDomain.FiniteAdeleRing _root_.Valued

namespace New

variable {K : Type*} [Field K] [NumberField K] {R S : Set (FinPlace K)}

attribute [local simp] WithZero.exp_neg

/-- Two nonzero fractional ideals with the same exponent at every prime are equal. -/
@[ext]
lemma fractionalIdeal_count_ext {I J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ}
    (h_count : ∀ v : FinPlace K, count K v I.val = count K v J) :
    I = J := by
  -- A nonzero fractional ideal is the product of the primes raised to its exponents.
  rw [Units.ext_iff, ← finprod_heightOneSpectrum_factorization' K I.ne_zero,
    ← finprod_heightOneSpectrum_factorization' K J.ne_zero]
  simp only [h_count]

/-- The divisor map: a homomorphism `d` from the finite ideles to the nonzero fractional ideals such
that (a) an idele `a` is integral at `w` exactly when the exponent of `w` in `d a` is nonnegative,
(b) the kernel is the group of ideles that are units everywhere, (c) the chosen uniformiser at `w`
goes to the prime `w`, and (d) the idele of `x ∈ Kˣ` goes to the principal fractional ideal
`(x)`. -/
lemma exists_idele_divisor_hom :
    ∃ d : (𝔸f K)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ,
      -- (a)
      (∀ (a : (𝔸f K)ˣ) (w : FinPlace K), v (a.val w) ≤ 1 ↔ 0 ≤ count K w (d a).val) ∧
      -- (b)
      d.ker = idelesUnitOff ∅ ∧
      -- (c)
      (∀ w : FinPlace K, d (locIdele w (uniformizer w)) =
        FractionalIdeal.mk0 K ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ∧
      -- (d)
      ∀ x : Kˣ, d (principalIdele x) = toPrincipalIdeal (𝓞 K) K x := by
  classical
  -- The divisor of an idele `a` is the fractional ideal `∏ w ^ ord_w(a)`. The claims are
  -- checked exponent by exponent, since the exponents determine a nonzero fractional ideal
  -- (`fractionalIdeal_count_ext`).
  have h_exists_divisor (a : (𝔸f K)ˣ) : ∃ I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ,
      ∀ w : FinPlace K, count K w I.val = -log (v (a.val w)) := by
    refine ⟨.mk0 _ ?_, fun w ↦ count_finprod K w _ ?_⟩
    · -- a finite product of powers of nonzero primes is nonzero
      simp [finprod_ne_zero, zpow_ne_zero, ne_bot]
    · -- the exponent is `0` wherever `a` is a unit, so at all but finitely many places
      exact .mono (finite_setOf_valued_val_ne_one a) fun w' (h_unit : v (a.val w') = 1) ↦ by
        simp [h_unit]
  choose d hd using h_exists_divisor
  have hd_eq (a : (𝔸f K)ˣ) (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
      d a = I ↔ ∀ w : FinPlace K, (v (a.val w))⁻¹ = exp (count K w I.val) := by
    simp [New.fractionalIdeal_count_ext_iff, hd, isUnit_iff.mp, ← exp_inj (M := ℤ)]
  have hd_mul (a b : (𝔸f K)ˣ) : d (a * b) = d a * d b := by
    simp [hd_eq, hd, count_mul, isUnit_iff.mp, mul_comm]
  -- For `x = a / b` the order of `x` at `w` is the exponent of `w` in `(x) = (a) / (b)`.
  have h_val_principal (x : K) (hx : x ≠ 0) (w : FinPlace K) :
      (w.valuation K x)⁻¹ = exp (count K w (spanSingleton (nonZeroDivisors (𝓞 K)) x)) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
    obtain ⟨ha_ne, hb_ne⟩ : a ≠ 0 ∧ b ≠ 0 := by simpa using hx
    -- `(a / b) = (b)⁻¹ (a)`
    have h_span_eq : spanSingleton (nonZeroDivisors (𝓞 K))
        (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) =
        spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K b)⁻¹ *
          (Ideal.span {a} : Ideal (𝓞 K)) := by
      rw [coeIdeal_span_singleton, ← div_spanSingleton, spanSingleton_div_spanSingleton]
    -- the order of `a / b` is the order of `a` minus the order of `b`
    rw [count_well_defined K w (spanSingleton_ne_zero_iff.2 hx) h_span_eq, map_div₀,
      valuation_of_algebraMap, valuation_of_algebraMap, intValuation_if_neg w ha_ne,
      intValuation_if_neg w hb_ne, ← exp_sub, ← exp_neg, neg_sub_neg, neg_sub]
  -- A uniformiser at `p` gives an idele of order one at `p` and zero elsewhere.
  have h_val_uniformizer (p w : FinPlace K) :
      (v ((locIdele p (uniformizer p)).val w))⁻¹ = exp (if p = w then 1 else 0) := by
    obtain rfl | h_eq := eq_or_ne p w
    · simp [v_uniformizer]
    · simp [locIdele_apply_of_ne h_eq.symm, h_eq]
  refine ⟨.mk' d hd_mul, fun a w ↦ ?_, ext fun a ↦ ?_, fun p ↦ ?_, fun x ↦ ?_⟩
  · -- (a) `v (a w) ≤ 1` exactly when its order `-log (v (a w))` is nonnegative
    simp [hd, isUnit_iff.mp, ← exp_le_exp (G := ℤ)]
  · -- (b) the divisor is trivial exactly when every order is `0`
    simp [hd_eq, count_one, mem_idelesUnitOff]
  · -- (c) the uniformiser at `p` has order `1` at `p` and `0` elsewhere
    simpa [hd_eq, count_maximal] using h_val_uniformizer p
  · -- (d) the orders of `x` are the exponents of the principal ideal `(x)`
    simpa [hd_eq, principalIdele] using h_val_principal x x.ne_zero

/-- There is a homomorphism from the finite ideles to the class group whose kernel is generated by
the principal ideles and the ideles that are units everywhere. -/
lemma exists_idele_classGroup_hom :
    ∃ c : (𝔸f K)ˣ →* ClassGroup (𝓞 K), c.ker = principalIdele.range ⊔ idelesUnitOff ∅ := by
  -- Send an idele to the class of its divisor. The class is trivial iff the divisor is principal,
  -- that is, iff it is the divisor of a principal idele.
  obtain ⟨d, -, hd_ker, -, hd_principal⟩ := exists_idele_divisor_hom (K := K)
  refine ⟨(ClassGroup.mk K).comp d, ext fun a ↦ ?_⟩
  simp [← hd_ker, ← (equiv K).map_eq_one_iff, ← comap_map_eq, hd_principal]

/-- For every finite idele a of K, the power a^h, with h the class number of K, is a principal
idele times an idele that is a unit at every prime. -/
lemma pow_classNumber_mem_principal_sup (a : (𝔸f K)ˣ) :
    a ^ classNumber K ∈ principalIdele.range ⊔ idelesUnitOff ∅ := by
  -- The class of `a` has order dividing the class number.
  obtain ⟨c, hc⟩ := exists_idele_classGroup_hom (K := K)
  rw [← hc, MonoidHom.mem_ker, map_pow]
  exact pow_card_eq_one

end New

end IdeleClasses

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Kronecker
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.Subgroup.FixesLeft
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

attribute [local simp] _root_.GRHReadable.New.kroneckerGL
/-- For SK = 1 and J = T ⊗ Kᵀ, the homomorphism (g, h) ↦ h ⊗ (g⁻¹)ᵀ from U(S) × U(T) to U(J). -/
@[simps! apply_coe_val]
noncomputable def New.U.kroneckerHom [CommRing R] [StarRing R] {S K : Matrix n n R}
    {T : Matrix m m R} {J : Matrix (m × n) (m × n) R} (hS : S * K = 1) (h : J = T ⊗ₖ Kᵀ) :
    U S × U T →* U J :=
  MonoidHom.mk'
    (fun p ↦
      ⟨kroneckerGL p.2 (transposeGL p.1⁻¹), by
        -- For `p = (x, y)`: the Kronecker product of `yᴴ T y = T` and the inverse transpose of
        -- `xᴴ S x = S`.
        simpa [U, inv_eq_right_inv hS, h, conjTranspose_nonsing_inv, conjTranspose_kronecker,
          conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul,
          Matrix.mul_inv_rev] using!
          congr($(p.2.2) ⊗ₖ $(p.1.2)⁻¹ᵀ)⟩)
    (fun _ _ ↦ Subtype.ext <| Units.ext <| by simp [← mul_kronecker_mul])
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The module of an idele, Haar measure scaling and the norm map on finite adeles

This file studies the module of an idele of a number field `E`, its relation to Haar measure, and
its behaviour under norms. Here `New.𝔸 E` has one copy of `ℂ` for each infinite place. The module
`New.ideleAbs` is therefore the product of the squared norms at the infinite places and of the norms
at the finite places. The generalised index `New.genIndex a` of a finite idele, defined through the
scaling of Haar measure, is the inverse of its module; it is `[Ô : a Ô]` when `a` is integral. For
an extension `L / K` of number fields, the algebra norm `New.adeleNorm` on finite adeles preserves
the module.

## Main definitions and results

* `New.ideleAbs`: the module is multiplicative, and it is a continuous positive character
  (`New.continuous_ideleAbs`, `New.ideleAbs_pos`).
* `New.ideleAbs_toAdele`: the product formula for the diagonal embedding `New.toAdele`, for a
  totally complex `E`.
* `New.finIdeleAbs`: the module `∏ ‖x_w‖` of a finite idele; `New.finIdeleAbs_principalIdele` is the
  finite part of the product formula.
* `New.genIndex_eq_inv_finIdeleAbs`, `New.genIndex_eq_inv_norm`: for a finite idele, or an element
  of `E_wˣ`, the index `New.genIndex` is the inverse of its module.
* `New.map_mulVec_haar_finAdele`, `New.volume_map_mulVec_adele`, `New.volume_map_mul_mul_adele`:
  pushing Haar measure forward along `x ↦ a x` or `x ↦ a x b` divides it by the module of the
  determinant of that map.
* `New.finIdeleAbs_adeleNorm`: the norm keeps the module `New.finIdeleAbs` of a finite idele.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E`, and the subring of those that are integral at
  every finite place.
* `New.FinPlace E`, `New.LocField w`: the finite places of `E` and the completion `E_w`; `w.q` is
  the order of the residue field at `w`, and `w.below K` is the place of a subfield `K` below `w`.
* `New.locIdele w x`: the finite idele with component `x` at `w` and `1` elsewhere.
* `New.idelesUnitOff S`: the finite ideles that are units at all places outside `S`.
* `New.genIndex a`: the inverse of the factor by which multiplication by a unit `a` scales Haar
  measure, and `0` for a non-unit.

## Relation to the literature

Known result: the module of an idele, the product formula and the scaling of Haar measure.

Part of a known result: functoriality of ideles under the norm map, restricted here to the module
and to supports.
-/

/-!
## The module of an idele and the product formula

* `New.ideleAbs_star`, `New.ideleAbs_eq_one_of_mem_unitary`: for a CM field, the module is invariant
  under conjugation, and unitary ideles have module `1`.
-/

section AdelicAbs

open _root_.NumberField _root_.NumberField.FinitePlace _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Valued

namespace New

variable {E : Type*} [Field E] [NumberField E] {x : (𝔸 E)ˣ}

/-- The module `|x|` of an element of `(𝔸 E)ˣ`, as a homomorphism to `ℝ`: the product of the
squared norms of the components at the infinite places (each a copy of `ℂ`) and of the norms at the
finite places. For a totally complex `E` this is the idelic module. -/
noncomputable def ideleAbs : (𝔸 E)ˣ →* ℝ where
  toFun x := (∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2) *
    ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), ‖(x : 𝔸 E).2 w‖
  map_one' := by simp
  map_mul' x y := by
    -- an idele is a unit at almost all finite places, so the infinite product splits
    have h_finite (z : (𝔸 E)ˣ) : (Function.mulSupport fun w ↦ ‖(z : 𝔸 E).2 w‖).Finite := by
      refine (finite_setOf_valued_val_ne_one (z.map (snd _ (𝔸f E)))).subset ?_
      simp +contextual [norm_def, not_imp_not]
    simp [sq, field, finprod_mul_distrib (h_finite x) (h_finite y), Finset.prod_mul_distrib]

lemma ideleAbs_apply (x : (𝔸 E)ˣ) :
    ideleAbs x =
      (∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2) * ∏ᶠ w : FinPlace E, ‖(x : 𝔸 E).2 w‖ := rfl

@[simp]
lemma ideleAbs_nonneg_and_ne_zero : 0 ≤ ideleAbs x ∧ ideleAbs x ≠ 0 := by
  refine ⟨mul_nonneg ?_ (finprod_nonneg fun w ↦ norm_nonneg _), (toHomUnits ideleAbs x).ne_zero⟩
  positivity

@[simp]
lemma ideleAbs_pos : 0 < ideleAbs x :=
  lt_of_le_of_ne' ideleAbs_nonneg_and_ne_zero.1 ideleAbs_nonneg_and_ne_zero.2

/-- If the idele `x` has valuation `1` at every finite place, then its module is the product of the
squared norms of its components at the infinite places. -/
lemma ideleAbs_eq_prod_of_v_eq_one (hx_unit : ∀ w : FinPlace E, v ((x : 𝔸 E).2 w) = 1) :
    ideleAbs x = ∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2 := by
  simp [ideleAbs_apply, norm_def, hx_unit]

/-- A finite idele that is a unit at every finite place has module `1`. -/
lemma ideleAbs_finIdeleIncl_eq_one {y : (𝔸f E)ˣ} (hy : y ∈ idelesUnitOff ∅) :
    ideleAbs (finIdeleIncl y) = 1 := by
  simp [ideleAbs_eq_prod_of_v_eq_one (x := finIdeleIncl y) (by simpa using hy)]

/-- The module `ideleAbs` is continuous on the idele group of `E`. -/
@[fun_prop]
lemma continuous_ideleAbs : Continuous (ideleAbs (E := E)) := by
  -- near `1` the finite components are units, so only the infinite places contribute
  refine continuous_of_continuousAt_one _ ?_
  have h_near : ∀ᶠ x : (𝔸 E)ˣ in nhds 1, x.map (snd _ (𝔸f E)) ∈ idelesUnitOff ∅ :=
    ((isOpen_idelesUnitOff ∅).preimage (continuous_snd.units_map _)).mem_nhds (by simp)
  refine ContinuousAt.congr
    (f := fun x : (𝔸 E)ˣ ↦ ∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2) (by fun_prop) ?_
  filter_upwards [h_near] with x hx using (ideleAbs_eq_prod_of_v_eq_one (by simpa using hx)).symm

/-- For `x : E`, the product of the norms of the components of the principal finite adele `x` is the
product of `w x` over Mathlib's finite places `w` of `E`. -/
lemma finprod_norm_algebraMap_apply (x : E) :
    ∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) x w‖ = ∏ᶠ w : FinitePlace E, w x := by
  rw [← finprod_comp_equiv equivHeightOneSpectrum.symm]
  exact finprod_congr fun w ↦ (equivHeightOneSpectrum_symm_apply w x).symm

variable [IsCMField E]

/-- For a CM field `E`, the module of an idele `x` is invariant under complex conjugation. -/
@[simp]
lemma ideleAbs_star : ideleAbs (star x) = ideleAbs x := by
  -- conjugation keeps the infinite absolute values and permutes the finite places
  have h_inf : ∏ w : InfinitePlace E, ‖(↑(star x) : 𝔸 E).1 w‖ ^ 2 =
      ∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2 := by simp
  have h_fin : ∏ᶠ w : FinPlace E, ‖(↑(star x) : 𝔸 E).2 w‖ = ∏ᶠ w : FinPlace E, ‖(x : 𝔸 E).2 w‖ :=
    finprod_eq_of_bijective star star_involutive.bijective fun w ↦
      show ‖(↑(star x) : 𝔸 E).2 w‖ = ‖(x : 𝔸 E).2 (star w)‖ by simp [norm_def]
  rw [ideleAbs_apply, ideleAbs_apply, h_inf, h_fin]

end New

end AdelicAbs

/-!
## Scaling of Haar measure by the module

The index `New.genIndex` is first compared with the module. Both are multiplicative, so at a single
place `w` it is enough, by `New.eq_norm_inv_of_uniformizer`, to treat uniformisers, whose index is
the order `w.q` of the residue field.

Conventions: `v` is the multiplicative valuation, `exp (-1)` on uniformisers.
-/

section AdelicModulus

open _root_.NumberField _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.Measure _root_.MeasureTheory.Measure _root_.WithZero _root_.Valued _root_.LinearMap _root_.MeasureTheory.Measure.LinearMap _root_.Units _root_.NumberField.Units _root_.Valuation _root_.Valuation.IsUniformizer _root_.Valuation.IsRankOneDiscrete _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.NumberField.FinitePlace _root_.Algebra

namespace New

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E}

/-! ### Valuations and absolute values at a finite place -/

/-- The norm of a nonzero `x` in `E_w` is `w.q ^ k`, where `w.q` is the order of the residue field
and `v x = exp k`. -/
lemma norm_locField_eq_q_zpow {x : LocField w} (hx : x ≠ 0) : ‖x‖ = w.q ^ (v x).log := by
  simp [FinitePlace.norm_def, WithZeroMulInt.toNNReal, hx, toAdd_unzero_eq_log]

/-- A homomorphism `χ : E_wˣ → ℝ` that takes the value `w.q`, the order of the residue field, on
every uniformiser is the inverse of the normalised absolute value. -/
lemma eq_norm_inv_of_uniformizer (χ : (LocField w)ˣ →* ℝ)
    (hχ : ∀ {x : (LocField w)ˣ}, v x.val = exp (-1) → χ x = w.q) {x : (LocField w)ˣ} :
    χ x = ‖x.val‖⁻¹ := by
  -- With `π = uniformizer w` and `k = (v x).log`, both `π` and `x * π ^ k * π` are uniformisers, so
  -- `χ` is `w.q` on both. Hence `χ x * w.q ^ k = 1`, and `‖x‖ = w.q ^ k`.
  have h_prod : χ (x * uniformizer w ^ (v x.val).log * uniformizer w) = w.q :=
    hχ (by simp [WithZero.exp_neg])
  have h_mul : χ x * (w.q : ℝ) ^ (v x.val).log = 1 := by simpa [hχ (v_uniformizer w)] using h_prod
  rw [norm_locField_eq_q_zpow x.ne_zero, eq_inv_of_mul_eq_one_left h_mul]

/-! ### The module of a finite idele -/

/-- The module `|x|` of a finite idele `x`: the module `New.ideleAbs` of the idele with finite part
`x` and component `1` at the infinite places. -/
noncomputable def finIdeleAbs : (𝔸f E)ˣ →* ℝ := ideleAbs.comp finIdeleIncl

lemma finIdeleAbs_apply (x : (𝔸f E)ˣ) : finIdeleAbs x = ∏ᶠ w : FinPlace E, ‖x.val w‖ := by
  simp [finIdeleAbs, ideleAbs_apply]

/-- The product formula, finite part: for `x` in `Eˣ`, with `principalIdele x` its diagonal image in
`(𝔸f E)ˣ`, the product of the normalised absolute values `|x|_w` over the finite places is
`|N_{E/ℚ}(x)|⁻¹`. -/
@[simp]
lemma finIdeleAbs_principalIdele (x : Eˣ) :
    finIdeleAbs (principalIdele (x : Eˣ)) = |Algebra.norm ℚ x.val|⁻¹ := by
  rw [← prod_eq_inv_abs_norm x.ne_zero, ← finprod_norm_algebraMap_apply, finIdeleAbs_apply]
  rfl

@[simp]
lemma finIdeleAbs_locIdele (x : (LocField w)ˣ) : finIdeleAbs (locIdele w x) = ‖x.val‖ := by
  simp +contextual [finIdeleAbs_apply, finprod_eq_single _ w]

/-! ### The generalised index as the inverse of the module -/

/-- Reduction modulo `w` maps the integral finite adeles onto the residue field at `w`. -/
lemma reduceAt_surjective (w : FinPlace E) : Function.Surjective (reduceAt w) := fun y ↦ by
  obtain ⟨a, rfl⟩ := algebraMap_ResField_surjective w y
  exact ⟨algebraMap (𝓞 E) (Ô E) a, reduceAt_algebraMap w a⟩

/-- For a uniformiser `x` at `w`, let `a` be the finite idele with component `x` at `w` and `1`
elsewhere. Its generalised index `[Ô : a Ô]` is the order `w.q` of the residue field. -/
lemma genIndex_locIdele_of_v_eq_exp_neg_one {x : (LocField w)ˣ} (hx : v x.val = exp (-1)) :
    genIndex (locIdele w x).val = w.q := by
  -- The idele generates the kernel of reduction modulo `w`, which maps `Ô` onto the residue field.
  have h_mem : (locIdele w x).val ∈ Ô E := by
    simp +contextual +decide [mem_Ô, ← and_forall_ne w, hx]
  have h_ker : Ideal.span {(⟨(locIdele w x).val, h_mem⟩ : Ô E)} = RingHom.ker (reduceAt w) := by
    ext y
    -- divisibility is tested place by place, and away from `w` the condition is integrality of `y`
    have h_dvd : (∃ z ∈ Ô E, y.val = (locIdele w x).val * z) ↔ v (y.val w) < 1 := by
      simp +contextual [exists_eq_mul_iff_v_le, ← and_forall_ne w, mem_Ô.1, hx, ← lt_mul_exp_iff_le,
        ← WithZero.exp_add]
    simpa [Ideal.mem_span_singleton, Subtype.ext_iff, dvd_def] using h_dvd
  rw [genIndex_eq_card isOpen_Ô isCompact_Ô h_mem (Units.isUnit _), h_ker,
    Nat.card_congr (quotientKerEquivOfSurjective (reduceAt_surjective w)).toEquiv, card_ResField]

/-- The generalised index `genIndex` of a finite idele, the inverse of the factor by which it scales
Haar measure, is the inverse of its module. -/
lemma genIndex_eq_inv_finIdeleAbs (a : (𝔸f E)ˣ) : genIndex a.val = (finIdeleAbs a)⁻¹ := by
  -- The two sides agree on a subgroup `H`. It contains the unit ideles, so it is open and closed,
  -- and it suffices to treat ideles with one component (`mem_of_locIdele_mem`), and then local
  -- uniformisers.
  let χ : (𝔸f E)ˣ →* ℝ := genIndex.toMonoidHom.comp (coeHom (𝔸f E))
  let H : Subgroup (𝔸f E)ˣ := χ.eqLocus (invMonoidHom.comp finIdeleAbs)
  have mem_H {b : (𝔸f E)ˣ} : b ∈ H ↔ genIndex b.val = (finIdeleAbs b)⁻¹ := Iff.rfl
  -- a unit of `Ô` has index `1` and module `1`
  have h_units : idelesUnitOff ∅ ≤ H := fun u hu ↦ by
    have hu_val : ∀ w : FinPlace E, v (u.val w) = 1 := by simpa using hu
    have h_index : genIndex u.val = 1 := by
      simp [genIndex_eq_card isOpen_Ô isCompact_Ô, mem_Ô, hu_val, Nat.card_unique]
    simp [mem_H, h_index, finIdeleAbs, ideleAbs_finIdeleIncl_eq_one hu]
  have h_loc (w : FinPlace E) (x : (LocField w)ˣ) : locIdele w x ∈ H := by
    have h_char : (χ.comp (locIdele w)) x = ‖x.val‖⁻¹ :=
      eq_norm_inv_of_uniformizer (χ.comp (locIdele w)) genIndex_locIdele_of_v_eq_exp_neg_one
    simpa [mem_H, χ] using h_char
  have h_closed : IsClosed (H : Set (𝔸f E)ˣ) :=
    isClosed_of_isOpen H (isOpen_mono h_units (isOpen_idelesUnitOff ∅))
  exact mem_H.1 (mem_of_locIdele_mem h_closed fun w ↦ h_loc w _)

/-! ### Linear maps and Haar measure -/

/-- The determinant of the conjugate transpose of a matrix in GL_n of the adeles is the conjugate of
its determinant. -/
@[simp]
lemma det_star [IsCMField E] (a : GL n (𝔸 E)) : (star a).det = star a.det :=
  ext (det_conjTranspose _)

end New

end AdelicModulus

/-!
## The generalised index of a field element

* `New.genIndex_natCast`: for a natural number `k` and a CM field `E` it is `(k ^ r) ^ 2`, with
  `r` the number of infinite places of `E`.
-/

section IndexOfRationals

variable {E : Type*} [Field E] [NumberField E]

/-- For a number field `E`, the generalised index `New.genIndex` of `x : E`, as a finite adele, is
the absolute value of the norm of `x` to `ℚ`. -/
@[simp]
lemma New.genIndex_algebraMap (x : E) : genIndex (x : 𝔸f E) = |↑(Algebra.norm ℚ x)| := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [genIndex.map_nonunit]
  · -- `genIndex` is the inverse of `finIdeleAbs` on ideles, which the product formula computes
    simpa using genIndex_eq_inv_finIdeleAbs (principalIdele (Units.mk0 x hx))

end IndexOfRationals

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

section AdeleNorm

open _root_.Module _root_.Algebra _root_.NumberField _root_.Units _root_.NumberField.Units

namespace New

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

instance instFree𝔸f : Free (𝔸f K) (𝔸f L) := .of_basis (adeleBasis (finBasis K L))

instance instFinite𝔸f : Module.Finite (𝔸f K) (𝔸f L) := .of_basis (adeleBasis (finBasis K L))

/-- For an extension L/K of number fields, the algebra norm from the finite adeles of L to the
finite adeles of K, as a multiplicative map. -/
noncomputable abbrev adeleNorm : 𝔸f L →* 𝔸f K := Algebra.norm (S := 𝔸f L) (𝔸f K)

/-- The norm map from the finite adeles of `L` to those of `K` is continuous. -/
@[fun_prop]
lemma continuous_adeleNorm : Continuous (adeleNorm K L) := by
  -- Pull back along the coordinates for a basis of `L / K`, a homeomorphism; there the norm is the
  -- determinant of a matrix that depends linearly on the coordinates.
  rw [(isHomeomorph_adeleCombination (finBasis K L)).isQuotientMap.continuous_iff]
  simp only [Fintype.linearCombination, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def,
    norm_eq_matrix_det (Free.chooseBasis ..), map_sum, map_smul]
  fun_prop

/-- The norm of an element `x` of `L`, regarded as a finite adele, is the field norm of `x`. -/
@[simp]
lemma adeleNorm_algebraMap (x : L) : adeleNorm K L x = Algebra.norm K x := by
  -- A basis of `L / K` is also a basis of the adeles (`adeleBasis`), and multiplication by `x` has
  -- the same matrix in both, as elements of `L` have the same coordinates in both.
  let b : Basis (Fin (finrank K L)) K L := finBasis K L
  have h_repr (z : L) (i : Fin (finrank K L)) :
      (adeleBasis b).repr (z : 𝔸f L) i = (b.repr z i : 𝔸f K) := by
    simp [adeleBasis, ← adeleCombination_repr b]
  have h_mat : leftMulMatrix (adeleBasis b) (x : 𝔸f L) =
      (leftMulMatrix b x).map (algebraMap K (𝔸f K)) := by
    ext i j : 1
    simp [leftMulMatrix_eq_repr_mul, ← h_repr, adeleBasis]
  rw [norm_eq_matrix_det (adeleBasis b), h_mat, norm_eq_matrix_det b, RingHom.map_det]
  rfl

/-- For `a` a finite adele of `K`, the norm to `K` of its image in the adeles of `L` is
`a ^ [L : K]`. -/
lemma adeleNorm_finAdeleIncl (a : 𝔸f K) :
    adeleNorm K L (finAdeleIncl K L a) = a ^ finrank K L := by
  -- both sides are continuous, so it suffices to compare them on the dense subset `K`
  revert a
  exact denseRange_algebraMap_finAdele.eq (by simp) (by fun_prop) (by fun_prop)

variable {L} in
/-- For an extension L/K, a finite place w of L and v = `FinPlace.below K w` the place of K below w,
the local norm L_w^× → K_v^×: the v-component of the adelic norm of the idele supported at w. -/
noncomputable def localNorm (w : FinPlace L) : (LocField w)ˣ →* (LocField (FinPlace.below K w))ˣ :=
  ((ideleAt (w.below K)).comp (map (adeleNorm K L))).comp (locIdele w)

variable {K L}

lemma adeleNorm_mem_Ô {y : 𝔸f L} (hy : y ∈ Ô L) : adeleNorm K L y ∈ Ô K := by
  -- `𝓞 L` is dense in `Ô L`, the set `Ô K` is closed, and norms of integers are integers
  refine Set.MapsTo.closure_left ?_ (by fun_prop) isCompact_Ô.isClosed
    (Subtype.dense_iff.1 denseRange_algebraMap_Ô hy)
  simpa using fun a ↦ isIntegral_norm K a.prop

/-- For number fields L/K, a finite place w of L and y in L_w^×, the norm to K of the finite idele
`locIdele w y` (y at w and 1 elsewhere) has component `localNorm K w y` at the place below w and 1
at every other place. -/
lemma adeleNorm_locIdele (w : FinPlace L) (y : (LocField w)ˣ) :
    (locIdele w y).map (adeleNorm K L) = locIdele (FinPlace.below K w) (localNorm K w y) := by
  ext v : 2
  by_cases hv : v = w.below K
  · subst hv
    simp [localNorm, ideleAt]
  · -- Let `e` be the image in `𝔸f L` of the idempotent at `v`. It vanishes at `w`, and
    -- `locIdele w y` is `1` away from `w`, so `e * locIdele w y = e`.
    let e : 𝔸f L := finAdeleIncl K L (idem {v})
    have e_mul : e * (locIdele w y).1 = e := by
      simp_all [e, DFunLike.ext_iff, ← and_forall_ne w, adeleMap_apply, eq_comm]
    -- Take norms and look at `v`, where the norm of `e`, a power of the idempotent, is `1`.
    simpa [e, adeleNorm_finAdeleIncl, hv] using congrArg (adeleNorm K L · v) e_mul

/-- If every component of the finite idele `y` of `L` is a unit of the local integers, that is, `y`
is in `idelesUnitOff ∅`, then every component of its norm to `K` has valuation `1`. -/
lemma v_adeleNorm_eq_one {y : (𝔸f L)ˣ} (hy : y ∈ idelesUnitOff ∅)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Valued.v (adeleNorm K L y.val v) = 1 := by
  -- `y` is a unit of `Ô L`, and the norm maps `y` and `y⁻¹` into `Ô K`.
  have h_unit : y.map (adeleNorm K L) ∈ (Ô K).units :=
    (idelesUnitOff_empty.le hy).imp adeleNorm_mem_Ô adeleNorm_mem_Ô
  exact mem_idelesUnitOff.1 (idelesUnitOff_empty.ge h_unit) v (Set.notMem_empty v)

variable [IsCMField K] [IsCMField L]

/-- For an extension `L / K` of CM fields, the norm `adeleNorm K L` of finite adeles commutes with
complex conjugation, written `star`. -/
@[simp]
lemma adeleNorm_star (z : 𝔸f L) : adeleNorm K L (star z) = star (adeleNorm K L z) := by
  -- conjugation on both rings of adeles is compatible with the inclusion, so it respects the norm
  rw [norm_eq_of_equiv_equiv starRingAut starRingAut (RingHom.ext (adeleMap_star _)) (star z)]
  simp [RingEquiv.symm_apply_eq]

end New

end AdeleNorm

/-!
## Preservation of the module by the norm, and local norms

* `New.norm_localNorm`, `New.v_localNorm`: for an idele with one component `y` at `w`
  (`New.locIdele`), the norm at the place below has absolute value `‖y‖` and valuation `v y ^ f`,
  where `f` is the residue degree.

The local statements follow from the global one, which rests on the product formula and the
finiteness of the class group.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.ClassSums
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Class sums as integrals over Γ\G, orbit unfolding and means over compact subgroups

For subgroups `Γ`, `K` of a topological group `G`, `New.classSum Γ K f` is the sum of
`f g / #(Γ ∩ g K g⁻¹)` over representatives `g` of `Γ \ G / K`, where
`Γ ∩ g K g⁻¹ = New.classAut Γ K g`. The integral over `Γ \ G` with `vol K = 1` is defined from class
sums as the finite sum `New.classIntegral`, also called the mean (it is an average when `Γ = ⊥` and
`K` is the whole group). No measure theory is used. The mean `New.classIntegral` is used to average
smooth representations over compact subgroups.

## Main definitions and results

* `New.classIntegral`: the class sum at the level `rightStabilizer f ⊓ K`, divided by its index in
  `K`.
* `New.HasFiniteType`: finitely many classes and finite stabilisers, with `K` open and compact.
* `New.classSum_eq_relIndex_smul`: change of level, by double counting.
* `New.classIntegral_eq_classSum_mul`, `New.classIntegral_eq_inv_smul_classSum`: for left
  Γ-invariant f, the mean can be computed at a smaller open level that fixes f, or one whose
  conjugate by some a lies in K and fixes f (then for the right translate of f by a).
* `New.classIntegral_sum`: for smooth left Γ-invariant functions, the mean commutes with finite
  sums, additive maps and right translation.
* `New.compactMean ρ H`: the mean over H. It is invariant under H on both sides
  (`New.apply_compactMean`, `New.compactMean_apply`), projects onto the H-fixed vectors
  (`New.compactMean_mem_levelSpace`, `New.compactMean_eq_self`), and is self-adjoint for an
  invariant scalar product (`New.IsUnitary.compactMean_adjoint`).

Notions from other files:
* `Subgroup.FixesLeft`: `Γ.FixesLeft f` says that `f (γ * g) = f g` for all γ in Γ and g in G.
* `New.levelSpace π K χ`: For a representation π of G, a subgroup K and a character χ of K (by
  default trivial), the submodule of vectors v with π(k)v = χ(k)v for all k in K.

## Relation to the literature

Known result: weighted class sums for a pair (G,K), as in the theory of abstract Hecke operators and
of algebraic modular forms. They make sense for values in any rational vector space, without a Haar
measure. Source: G. Shimura, Introduction to the Arithmetic Theory of Automorphic Functions
(1971), ch. 3; B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93; M. Greenberg and
J. Voight, Lattice methods for algebraic modular forms on classical groups, arXiv 1209.2460.
-/

noncomputable section

section ClassMean

open _root_.Pointwise _root_.DoubleCoset _root_.GRHReadable.Finset _root_.Finset _root_.SetLike _root_.Function _root_.MulAut _root_.GRHReadable.Subgroup _root_.Subgroup _root_.IsTopologicalGroup

namespace New

section Definitions

variable {G W W' : Type*} [Group G]

/-! ### Definitions -/

/-- The subgroup of k in G with f(gk) = f(g) for all g. -/
def rightStabilizer (f : G → W) : Subgroup G where
  carrier := {k : G | ∀ g : G, f (g * k) = f g}
  mul_mem' {a b} ha hb g := by rw [← mul_assoc, hb, ha]
  one_mem' g := by rw [mul_one]
  inv_mem' {a} ha g := by rw [← ha, inv_mul_cancel_right]

@[simp] lemma mem_rightStabilizer {f : G → W} {k : G} :
    k ∈ rightStabilizer f ↔ ∀ g : G, f (g * k) = f g := .rfl

variable (Γ K K' : Subgroup G) [AddCommGroup W] [Module ℚ W] (f : G → W) [TopologicalSpace G]

/-- The class sum of `f` at the level `K ∩ Stab f`, divided by the index of that level in `K`. It is
the finite-sum analogue, defined without measure theory, of the integral of `f` over `Γ \ G` for the
Haar measure with `vol K = 1`, and is meant for `(Γ, K)` of finite type and `f` smooth and left
`Γ`-invariant. -/
def classIntegral : W :=
  ((rightStabilizer f).relIndex K : ℚ)⁻¹ • classSum Γ (rightStabilizer f ⊓ K) f

/-- The pair `(Γ, K)` has finite type: `K` is compact and open, `Γ \ G / K` is finite and every
`Γ ∩ g K g⁻¹` is finite. -/
class HasFiniteType : Prop where
  /-- There are finitely many double cosets `Γ g K`. -/
  finite_classes : Finite (DoubleCoset.Quotient (Γ : Set G) K)
  /-- The stabiliser `Γ ∩ g K g⁻¹` of each point `g K` is finite. -/
  finite_aut (g : G) : Finite (classAut Γ K g)
  /-- `K` is open in `G`. -/
  isOpen : _root_.IsOpen (K : Set G)
  /-- `K` is compact. -/
  isCompact : IsCompact (K : Set G)

-- `open New.HasFiniteType` turns the two finiteness fields into instances and gives every finite
-- type a `Fintype` instance.
scoped[GRHReadable.New.HasFiniteType] attribute [instance] HasFiniteType.finite_classes HasFiniteType.finite_aut
  Fintype.ofFinite

open _root_.GRHReadable.New.HasFiniteType

/-! ### Smooth invariant functions, double cosets and their stabilisers -/

omit [TopologicalSpace G] in
/-- Every class in Γ\G/K' is the class of x q, with x the representative of a class in Γ\G/K and q
the representative of a coset in K/(K ∩ K'). -/
lemma surjective_doubleCoset_mk_mul :
    Surjective fun x : DoubleCosets Γ K × K ⧸ K'.subgroupOf K ↦
      DoubleCoset.mk Γ K' (x.1.out * x.2.out) := by
  refine Quot.ind fun g ↦ ?_
  -- The representative of the class of `g` is some `γ * g * k`; pair it with the coset of `k⁻¹`,
  -- whose representative is some `k⁻¹ * l` with `l ∈ K'`.
  obtain ⟨γ, hγ, k, hk, h_out⟩ : ∃ γ ∈ Γ, ∃ k ∈ K, (mk Γ K g).out = γ * g * k :=
    (eq ..).1 (out_eq' ..).symm
  lift k to K using hk
  obtain ⟨l, h_out'⟩ := QuotientGroup.mk_out_eq_mul (K'.subgroupOf K) k⁻¹
  exact ⟨(mk Γ K g, ↑k⁻¹), ((eq ..).2 ⟨γ, hγ, l, l.2, by simp [h_out, h_out', mul_assoc]⟩).symm⟩

/-- The set of left Γ-invariant functions G → W whose stabiliser under right translation is open. -/
def smoothInvariants : Set (G → W) :=
  {f : G → W | Γ.FixesLeft f ∧ _root_.IsOpen (rightStabilizer f : Set G)}

open scoped _root_.Classical in
/-- Let `u` be an injection into `G` whose range contains `Γ` (for example `id`, or the inclusion of
a group that contains `Γ`), and let `(Γ, K)` have finite type. The `γ` with `u γ ∈ Γ` and
`g⁻¹ (u γ) h ∈ K` form a finite set, with as many elements as `Γ ∩ g K g⁻¹` if `g` and `h` lie in
one class of `Γ \ G / K` and with none otherwise. -/
lemma exists_transporter {Δ : Type*} {u : Δ → G} (hu : Injective u)
    (hΓ : (Γ : Set G) ⊆ Set.range u) (K : Subgroup G) [HasFiniteType Γ K] (g h : G) :
    ∃ s : Finset Δ, (∀ γ : Δ, γ ∈ s ↔ u γ ∈ Γ ∧ g⁻¹ * u γ * h ∈ K) ∧
      #s = if mk Γ K g = mk Γ K h then Nat.card (classAut Γ K g) else 0 := by
  split_ifs with h_class
  · -- If `h = a * g * k`, the condition on `γ` says that `u γ * a` lies in `classAut Γ K g`. Take
    -- the preimage under `u` of `classAut Γ K g * a⁻¹`, which lies in `Γ`, so in the range of `u`.
    obtain ⟨a, ha, k, hk, rfl⟩ : ∃ a ∈ Γ, ∃ k ∈ K, h = a * g * k := (eq ..).1 h_class
    let A : Finset G := univ.map ⟨(classAut Γ K g).subtype, (classAut Γ K g).subtype_injective⟩
    refine ⟨(A.map (Equiv.divRight a)).preimage u hu.injOn, fun γ ↦ ?_, ?_⟩
    · simp [A, ha, hk, ← mul_assoc, mul_mem_cancel_right]
    · have h_sub : ∀ x ∈ A.map (Equiv.divRight a), x ∈ Γ := by
        simp +contextual [A, ha, mul_mem_cancel_right]
      rw [card_preimage, filter_eq_self.2 fun x hx ↦ hΓ (h_sub x hx), Nat.card_eq_fintype_card]
      simp [A]
  · -- Otherwise no `γ` qualifies, since `h = (u γ)⁻¹ * g * (g⁻¹ * u γ * h)`.
    exact ⟨∅, fun γ ↦ iff_of_false (Finset.notMem_empty γ) fun ⟨hγ, hK⟩ ↦
      h_class ((eq ..).2 ⟨(u γ)⁻¹, inv_mem hγ, g⁻¹ * u γ * h, hK, by group⟩), rfl⟩

end Definitions

open _root_.GRHReadable.New.HasFiniteType

variable {G W W' : Type*} [Group G] {Γ K K' : Subgroup G} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] {f : G → W}

/-- The order of the stabiliser `classAut Γ K g` depends only on the class ΓgK. -/
lemma card_classAut_out (g : G) :
    Nat.card (classAut Γ K g) = Nat.card (classAut Γ K (DoubleCoset.mk Γ K g).out) := by
  -- The representative is some `γ * g * k`, and conjugation by `γ` matches the two stabilisers.
  obtain ⟨γ, k, hγ, hk, h_out⟩ := mk_out_eq_mul Γ K g
  have h_mem (a : G) : a ∈ classAut Γ K g ↔ conj γ a ∈ classAut Γ K (mk Γ K g).out := by
    have h_right : g⁻¹ * (a * (g * k)) ∈ K ↔ g⁻¹ * (a * g) ∈ K := by
      simp [← mul_assoc, hk, mul_mem_cancel_right]
    simp [h_out, hγ, hk, h_right, mul_assoc, mul_mem_cancel_left, mul_mem_cancel_right]
  exact Nat.card_congr ((conj γ).subtypeEquiv h_mem)

/-- The integral over `Γ \ G` of a complex function commutes with multiplication by a constant. -/
@[simp] lemma classIntegral_const_mul (β : ℂ) (f : G → ℂ) :
    classIntegral Γ K (fun g : G ↦ β * f g) = β * classIntegral Γ K f := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp [classIntegral, classSum]
  · have h_stab : rightStabilizer (fun g ↦ β * f g) = rightStabilizer f :=
      Subgroup.ext (by simp [hβ])
    rw [classIntegral, h_stab, classIntegral]
    simp only [classSum, mul_finsum, mul_smul_comm]

/-- For subgroups `Γ`, `K` of `G` and `f : G → W`, `classSum Γ K f` is the sum over double cosets
`c ∈ Γ\G/K` of `f(g_c)/#(Γ ∩ g_c K g_c⁻¹)`. The integral `classIntegral Γ K f` is the class sum at
level `K ∩ Stab f` divided by that level's index in `K`. If `K` fixes `f` under right translation,
the two are equal. -/
lemma classIntegral_eq_classSum (hK : K ≤ rightStabilizer f) :
    classIntegral Γ K f = classSum Γ K f := by
  simp [classIntegral, relIndex_eq_one.2 hK, inf_eq_right.2 hK]

omit [AddCommGroup W] [Module ℚ W] in
/-- A left `Γ`-invariant and right `K`-invariant `f` takes the same value at `g` and at the chosen
representative of the double coset `Γ g K`. -/
lemma apply_doubleCoset_out (hl : Γ.FixesLeft f) (hK : K ≤ rightStabilizer f) (g : G) :
    f (mk Γ K g).out = f g := by
  obtain ⟨γ, k, hγ, hk, h_out⟩ := mk_out_eq_mul Γ K g
  rw [h_out, hK hk, hl γ hγ]

/-! ### Finite sums over the classes -/

variable [TopologicalSpace G]

/-- If `(Γ, K)` has finite type (finitely many classes, finite stabilisers, `K` compact open),
then so has `(Γ, K')` for every open subgroup `K'` of `K`. -/
lemma HasFiniteType.of_le [H : HasFiniteType Γ K] [IsTopologicalGroup G] (h_le : K' ≤ K)
    (h_open : _root_.IsOpen (K' : Set G)) : HasFiniteType Γ K' := by
  refine ⟨?_, fun g ↦ ?_, h_open,
    H.isCompact.of_isClosed_subset (isClosed_of_isOpen _ h_open) h_le⟩
  · -- The open subgroup `K'` has finite index in the compact group `K`, and every class for `K'`
    -- comes from a class for `K` and a coset of `K'` in `K`.
    have h_index : Finite (K ⧸ K'.subgroupOf K) :=
      Nat.finite_of_card_ne_zero (H.isCompact.relIndex_ne_zero h_open)
    exact .of_surjective _ (surjective_doubleCoset_mk_mul Γ K K')
  · have h_aut : classAut Γ K' g ≤ classAut Γ K g := inf_le_inf_left Γ (comap_mono h_le)
    exact .of_injective _ (Subgroup.inclusion_injective h_aut)

/-- The class sum of a nonnegative function that is positive at some class representative is
positive. -/
lemma classSum_pos [HasFiniteType Γ K] [PartialOrder W] [IsOrderedAddMonoid W]
    [PosSMulStrictMono ℚ W] (h_nonneg : ∀ g : G, 0 ≤ f g) {c : DoubleCosets Γ K}
    (hc : 0 < f c.out) : 0 < classSum Γ K f := by
  rw [classSum, finsum_eq_sum_of_fintype]
  have h_weight (q : DoubleCosets Γ K) : (0 : ℚ) < (Nat.card (classAut Γ K q.out) : ℚ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)
  exact sum_pos' (fun q _ ↦ smul_nonneg (h_weight q).le (h_nonneg _))
    ⟨c, mem_univ c, smul_pos (h_weight c) hc⟩

lemma classSum_one_pos [HasFiniteType Γ K] : (0 : ℝ) < classSum Γ K 1 :=
  classSum_pos (fun _ ↦ zero_le_one) (c := mk Γ K 1) zero_lt_one

/-- Additive maps commute with class sums. -/
lemma map_classSum [HasFiniteType Γ K] {F : Type*} [FunLike F W W'] [AddMonoidHomClass F W W']
    (L : F) (f : G → W) : L (classSum Γ K f) = classSum Γ K fun g : G ↦ L (f g) := by
  simp only [classSum, finsum_eq_sum_of_fintype, map_sum, map_rat_smul]

/-- The class sum commutes with finite sums of functions. -/
lemma classSum_sum [HasFiniteType Γ K] {ι : Type*} (s : Finset ι) (f : ι → G → W) :
    classSum Γ K (fun g : G ↦ ∑ i ∈ s, f i g) = ∑ i ∈ s, classSum Γ K (f i) := by
  simpa only [classSum, finsum_eq_sum_of_fintype, smul_sum] using sum_comm

variable [IsTopologicalGroup G]

/-! ### Change of level -/

/-- For `k ∈ K`, exactly one coset `q` in `K / (L ∩ K)` has `q.out⁻¹ * k ∈ L`. -/
lemma card_filter_out_inv_mul_mem_eq_one {G : Type*} [Group G] (K L : Subgroup G)
    [Fintype (K ⧸ L.subgroupOf K)] [DecidablePred (· ∈ L)] (k : K) :
    #{q : K ⧸ L.subgroupOf K | (q.out⁻¹ * k : G) ∈ L} = 1 := by
  classical
  have h_iff (q : K ⧸ L.subgroupOf K) : (q.out⁻¹ * k : G) ∈ L ↔ q = k := by
    conv_rhs => rw [← q.out_eq', QuotientGroup.eq, mem_subgroupOf]
    rfl
  simp only [h_iff, filter_eq', mem_univ, ite_true, card_singleton]

/-- Change of level and of variable in a class sum, for `(Γ, K)` and `(Γ, K')` of finite type. Let
`L = a⁻¹ K' a ≤ K`, and let `F g` be the value of `f` at the representative of the class
`Γ (g a) K`. Then the class sum `∑ F g / #(Γ ∩ g K' g⁻¹)` over `Γ \ G / K'` is the index `[K : L]`
times the class sum of `f` over `Γ \ G / K`. -/
lemma classSum_eq_relIndex_smul [H : HasFiniteType Γ K] [J : HasFiniteType Γ K']
    {L : Subgroup G} {F : G → W} (hLK : L ≤ K) (a : G) (hL : K'.comap (conj a) = L)
    (hfF : ∀ g : G, f (mk Γ K (g * a)).out = F g) :
    classSum Γ K' F = (L.relIndex K : ℚ) • classSum Γ K f := by
  classical
  -- Double counting. `T K g h` is the finite set of `γ ∈ Γ` with `g⁻¹ * γ * h ∈ K`; it has
  -- `#classAut Γ K g` elements if `g` and `h` lie in the same class and is empty otherwise.
  subst hL
  set L : Subgroup G := K'.comap (conj a) with hL
  have h_finite : Finite (K ⧸ L.subgroupOf K) := Nat.finite_of_card_ne_zero
    (H.isCompact.relIndex_ne_zero (J.isOpen.preimage (continuous_conj a)))
  have h_transporter (U : Subgroup G) [HasFiniteType Γ U] (g h : G) : ∃ T : Finset G,
      (∀ γ : G, γ ∈ T ↔ γ ∈ Γ ∧ g⁻¹ * γ * h ∈ U) ∧
      #T = if mk Γ U g = mk Γ U h then Nat.card (classAut Γ U g) else 0 :=
    exists_transporter Γ injective_id (by simp) U g h
  choose T hT card_T using h_transporter
  -- Sort `γ ∈ T K y (x * a)` by the coset `q` of `y⁻¹ * γ * (x * a) ∈ K`; as `L = a⁻¹ * K' * a`,
  -- the part belonging to `q` is `T K' (y * q.out * a⁻¹) x`.
  have h_split (x y : G) :
      #(T K y (x * a)) = ∑ q : K ⧸ L.subgroupOf K, #(T K' (y * q.out * a⁻¹) x) :=
    calc _ = ∑ γ ∈ T K y (x * a),
            #{q : K ⧸ L.subgroupOf K | q.out⁻¹ * (y⁻¹ * γ * (x * a)) ∈ L} := by
          rw [card_eq_sum_ones]
          exact sum_congr rfl fun γ hγ ↦
            (card_filter_out_inv_mul_mem_eq_one K L ⟨_, ((hT K y (x * a) γ).1 hγ).2⟩).symm
      _ = _ := by
        simp_rw [card_eq_sum_ones]
        refine sum_comm' fun γ q ↦ ?_
        have h_mem : q.out⁻¹ * (y⁻¹ * γ * (x * a)) ∈ L → γ ∈ Γ → y⁻¹ * γ * (x * a) ∈ K :=
          fun h_mem_L _ ↦ (K.mul_mem_cancel_left (K.inv_mem q.out.2)).1 (hLK h_mem_L)
        simpa [hT, hL, mul_assoc] using h_mem
  -- Only the class of `x * a` contributes to this class sum, and its weight cancels.
  have hF (x : G) : F x = classSum Γ K fun y ↦ (#(T K y (x * a)) : ℚ) • f y := by
    rw [classSum, finsum_eq_single _ (mk Γ K (x * a))]
    · rw [card_T, out_eq', ite_eq_left rfl, inv_smul_smul₀
        (Nat.cast_ne_zero.2 Nat.card_pos.ne'), hfF]
    · exact fun c hc ↦ by simp [card_T, out_eq', hc]
  -- Likewise at level `K'`, where `g` and the representative of its class have stabilisers of
  -- the same order.
  have h_point (g y : G) : classSum Γ K' (fun x ↦ (#(T K' g x) : ℚ) • f y) = f y := by
    rw [classSum, finsum_eq_single _ (mk Γ K' g)]
    · rw [card_T, out_eq', ite_eq_left rfl, card_classAut_out g,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
    · exact fun c hc ↦ by simp [card_T, out_eq', hc.symm]
  -- Insert `hF` and `h_split` and sum over the classes of `K'` first: each coset `q` gives `f y`.
  calc classSum Γ K' F
      = classSum Γ K' fun x ↦ classSum Γ K fun y ↦ ∑ q : K ⧸ L.subgroupOf K,
          (#(T K' (y * q.out * a⁻¹) x) : ℚ) • f y := by
        simp only [funext hF, h_split, Nat.cast_sum, sum_smul]
    _ = classSum Γ K fun y ↦ classSum Γ K' fun x ↦ ∑ q : K ⧸ L.subgroupOf K,
          (#(T K' (y * q.out * a⁻¹) x) : ℚ) • f y := by
        -- Interchange the two finite sums over classes; their weights commute.
        simp only [classSum, finsum_eq_sum_of_fintype, smul_sum, smul_smul]
        rw [sum_comm]
        simp only [mul_left_comm]
    _ = classSum Γ K fun y ↦ ∑ _q : K ⧸ L.subgroupOf K, f y := by simp only [classSum_sum, h_point]
    _ = classSum Γ K fun y ↦ (L.relIndex K : ℚ) • f y := by
        simp [relIndex, index_eq_card, Nat.cast_smul_eq_nsmul]
    _ = (L.relIndex K : ℚ) • classSum Γ K f :=
        (map_classSum (DistribSMul.toAddMonoidHom W (L.relIndex K : ℚ)) f).symm

/-- For `K' ≤ K` with `(Γ, K)` and `(Γ, K')` of finite type, the class sum of `1` at level `K'` is
`[K : K']` times that at level `K`. -/
lemma classSum_one_of_le [HasFiniteType Γ K] [HasFiniteType Γ K'] (h_le : K' ≤ K) :
    classSum Γ K' 1 = (K'.relIndex K : ℝ) * classSum Γ K 1 := by
  rw [classSum_eq_relIndex_smul (f := 1) (F := 1) h_le 1 (Subgroup.ext (by simp)) fun _ ↦ rfl,
    Rat.smul_def, Rat.cast_natCast]

/-- For left `Γ`-invariant `f`, and `(Γ, K)`, `(Γ, K')` of finite type, the integral is
`[K : K']⁻¹` times the class sum for `K'` of `g ↦ f (g * a)`, whenever `K' ≤ K` and `a⁻¹ K' a`
(written `K'.comap (conj a)`) lies in both `K` and the right stabiliser of `f`. -/
lemma classIntegral_eq_classSum_mul [H : HasFiniteType Γ K] [J : HasFiniteType Γ K']
    (hl : Γ.FixesLeft f) (a : G) (h_le : K'.comap (conj a) ≤ rightStabilizer f ⊓ K) (hK' : K' ≤ K) :
    classIntegral Γ K f = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' fun g : G ↦ f (g * a) := by
  -- Compare the class sums at the levels `K'` and `S = Stab f ∩ K` through `L = a⁻¹ K' a ≤ S`.
  set S : Subgroup G := rightStabilizer f ⊓ K with hS
  set L : Subgroup G := K'.comap (conj a)
  have hL_open : _root_.IsOpen (L : Set G) := J.isOpen.preimage (continuous_conj a)
  have HS : HasFiniteType Γ S := H.of_le inf_le_right (isOpen_mono h_le hL_open)
  have h_sum : classSum Γ K' (fun g ↦ f (g * a)) = (L.relIndex S : ℚ) • classSum Γ S f :=
    classSum_eq_relIndex_smul h_le a rfl fun _ ↦ apply_doubleCoset_out hl inf_le_left _
  -- The indices satisfy `[K : K'] = [S : L] [K : S]`: compute the mass `classSum Γ K' 1` directly
  -- and through `S`, then cancel the positive mass at level `K`.
  have h_index : K'.relIndex K = L.relIndex S * S.relIndex K := by
    have h_mass :
        (K'.relIndex K : ℝ) * classSum Γ K 1 = L.relIndex S * S.relIndex K * classSum Γ K 1 :=
      calc _ = classSum Γ K' 1 := (classSum_one_of_le hK').symm
        _ = (L.relIndex S : ℚ) • classSum Γ S 1 := classSum_eq_relIndex_smul h_le a rfl fun _ ↦ rfl
        _ = _ := by rw [classSum_one_of_le inf_le_right, Rat.smul_def, Rat.cast_natCast, mul_assoc]
    exact_mod_cast mul_right_cancel₀ classSum_one_pos.ne' h_mass
  have h_ne : (L.relIndex S : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (HS.isCompact.relIndex_ne_zero hL_open)
  calc classIntegral Γ K f = (S.relIndex K : ℚ)⁻¹ • classSum Γ S f := by
        rw [classIntegral, hS, inf_relIndex_right]
    _ = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' fun g : G ↦ f (g * a) := by
        rw [h_index, h_sum, Nat.cast_mul, mul_inv_rev, mul_smul, inv_smul_smul₀ h_ne]

/-- For left `Γ`-invariant `f`, the integral is `[K : K']⁻¹` times the class sum at a level
`K' ≤ K` that fixes `f`, for `(Γ, K)` and `(Γ, K')` of finite type. -/
lemma classIntegral_eq_inv_smul_classSum [HasFiniteType Γ K] [HasFiniteType Γ K']
    (hl : Γ.FixesLeft f) (h_fix : K' ≤ rightStabilizer f) (hK' : K' ≤ K) :
    classIntegral Γ K f = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' f := by
  simpa only [mul_one] using
    classIntegral_eq_classSum_mul hl 1 (fun k hk ↦ le_inf h_fix hK' (by simpa using hk)) hK'

/-! ### Additivity and translation invariance -/

/-- Let `(Γ, K)` have finite type, let the `f i` be smooth and left `Γ`-invariant, `φ i` additive
maps and `F g = ∑ i ∈ s, φ i (f i (g * a i))`. Then the integral of `F` is the sum of the `φ i` of
the integrals of the `f i`: the integral is additive, commutes with additive maps of the values and
does not change under right translation. -/
lemma classIntegral_sum [H : HasFiniteType Γ K] {ι : Type*} {F : G → W'} (s : Finset ι)
    (φ : ι → W →+ W') (a : ι → G) {f : ι → G → W} (hf : ∀ i : ι, f i ∈ smoothInvariants Γ)
    (hF : ∀ g : G, F g = ∑ i ∈ s, φ i (f i (g * a i))) :
    classIntegral Γ K F = ∑ i ∈ s, φ i (classIntegral Γ K (f i)) := by
  -- Compute every integral at one level `M`: the `k ∈ K` such that, for each `i ∈ s`, the
  -- conjugate `(a i)⁻¹ * k * a i` lies in `K` and fixes `f i`.
  have hf_left (i : ι) : Γ.FixesLeft (f i) := (hf i).1
  have hf_open (i : ι) : _root_.IsOpen (rightStabilizer (f i) : Set G) := (hf i).2
  let M : Subgroup G := K ⊓ ⨅ i : s, (rightStabilizer (f i) ⊓ K).comap (conj (a i)⁻¹)
  have hM_open : _root_.IsOpen (M : Set G) := by
    rw [coe_inf, coe_iInf]
    exact H.isOpen.inter (isOpen_iInter_of_finite fun i ↦
      ((hf_open i).inter H.isOpen).preimage (continuous_conj _))
  have hM : HasFiniteType Γ M := H.of_le inf_le_left hM_open
  have h_conj (i : ι) (hi : i ∈ s) : M.comap (conj (a i)) ≤ rightStabilizer (f i) ⊓ K :=
    fun k hk ↦ by simpa [mul_assoc] using mem_iInf.1 (Subgroup.mem_inf.1 hk).2 ⟨i, hi⟩
  have hF_left : Γ.FixesLeft F := fun γ hγ g ↦ by simp only [hF, mul_assoc, hf_left _ γ hγ]
  have hF_right : M ≤ rightStabilizer F := fun k hk g ↦ by
    rw [hF, hF]
    refine sum_congr rfl fun i hi ↦ congrArg (φ i) ?_
    have h_mem : (a i)⁻¹ * k * a i ∈ rightStabilizer (f i) :=
      (h_conj i hi (by simpa [mul_assoc] using hk)).1
    simpa [mul_assoc] using h_mem (g * a i)
  -- Class sums are finite rational combinations of values, so the `φ i` commute with them.
  rw [classIntegral_eq_inv_smul_classSum hF_left hF_right inf_le_left, funext hF, classSum_sum,
    smul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [classIntegral_eq_classSum_mul (hf_left i) (a i) (h_conj i hi) inf_le_left, map_rat_smul,
    map_classSum]

end New

end ClassMean

/-! ## Linearity of the integral over `Γ \ G`, and smooth functions -/

section Linearity

open _root_.GRHReadable.Finset _root_.Finset _root_.MulAut _root_.GRHReadable.Subgroup _root_.Subgroup _root_.IsTopologicalGroup

namespace New

variable {G W W' : Type*} [Group G] {Γ K : Subgroup G} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] {f : G → W} [TopologicalSpace G] [IsTopologicalGroup G]

/-- Let `(Γ, K)` have finite type. The integral `classIntegral Γ K` over `Γ \ G` is additive on
`smoothInvariants Γ`, the left `Γ`-invariant functions fixed on the right by an open subgroup. -/
lemma classIntegral_add [HasFiniteType Γ K] {g : G → W} (hf : f ∈ smoothInvariants Γ)
    (hg : g ∈ smoothInvariants Γ) :
    classIntegral Γ K (f + g) = classIntegral Γ K f + classIntegral Γ K g := by
  -- The case of the two summands `f` and `g` of `classIntegral_sum`.
  simpa using classIntegral_sum (F := f + g) (f := ![f, g]) univ (fun _ ↦ .id W) 1
    (Fin.forall_fin_two.2 ⟨hf, hg⟩) (by simp)

/-- Let `(Γ, K)` have finite type, let `f` be smooth and left `Γ`-invariant, `L` an additive map and
`F g = L (f (g * a))`. Then the integral of `F` over `Γ \ G` is `L` of the integral of `f`: the
integral commutes with additive maps and does not change under right translation. -/
lemma classIntegral_map_mul_right [HasFiniteType Γ K] (L : W →+ W') {F : G → W'} (a : G)
    (hf : f ∈ smoothInvariants Γ) (hF : ∀ g : G, F g = L (f (g * a))) :
    classIntegral Γ K F = L (classIntegral Γ K f) := by
  -- The case of a single summand, translated by `a`, of `classIntegral_sum`.
  simpa using classIntegral_sum {a} (fun _ ↦ L) id (fun _ ↦ hf) (by simpa using hF)

end New

end Linearity

/-!
## Unfolding class sums along an orbit

`New.classSum_card_orbit`: under `New.HasFiniteType`, if `G` acts on a set and `H` is the stabiliser
of a point `e`, the class sum of the number of points of `Γ e ∩ g K e` is the class sum of `1` for
the preimages of `Γ` and `K` in `H`.
-/

/-!
## Smooth and unitary representations and the mean over a compact subgroup

Averaging a smooth representation over a compact subgroup, without Haar measure: the mean is the
finite average `New.classIntegral` of a function that is fixed by a subgroup of finite index.

* `New.map_compactMean_of_const`: a semilinear map that is constant on the `H`-orbit of `x` takes
  the same value at the mean of `x`.
* `New.map_compactMean_of_factor`: the case of `φ ∘ ρ g` with `φ` invariant under a subgroup `K`
  and `H ⊆ (g⁻¹ K g) · Stab x`.
-/

section CompactMean

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Topology _root_.ComplexOrder _root_.DoubleCoset _root_.Module

namespace New

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (H : Subgroup G) {x : V} [TopologicalSpace G]

/-- The representation `ρ` is smooth: every vector is fixed by all `g` in some neighbourhood
of `1`. -/
class IsSmoothRep (ρ : Representation ℂ G V) : Prop where
  /-- The vector `x` is fixed by all `g` in some neighbourhood of `1`. -/
  eventually_fixed (x : V) : ∀ᶠ g : G in 𝓝 1, ρ g x = x

/-- A complex vector space is a rational vector space, so class integrals can take values in it. -/
local instance instModuleRat_solutions : Module ℚ V := .restrictScalars ℚ ℂ V

/-- There is one double coset `{1} \ G / G`. -/
instance instUniqueQuotientSingletonSetOfNatUniv_solutions : Unique (DoubleCoset.Quotient ({1} : Set G) (Set.univ : Set G)) where
  default := ⟦1⟧
  uniq q := q.out_eq.symm.trans ((eq ⊥ ⊤ _ _).2 (by simp)).symm

variable [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H]

/-- For a compact group `G` the pair `({1}, G)` has finite type. -/
instance instHasFiniteTypeBotSubgroupTopOfCompactSpace [CompactSpace G] : HasFiniteType (⊥ : Subgroup G) ⊤ where
  finite_classes := by simp [Fintype.finite]
  finite_aut g := by simp [Fintype.finite]
  isOpen := isOpen_univ
  isCompact := isCompact_univ

/-- For `ρ` smooth and `H` compact, the function `(a, b) ↦ ρ (a⁻¹ b) x` on `H × H` lies in
`smoothInvariants ⊥`: its stabiliser under right translation is open. -/
lemma orbit_mem_smoothInvariants (x : V) :
    (fun p : H × H ↦ ρ (p.1⁻¹ * p.2) x) ∈ smoothInvariants ⊥ := by
  -- Invariance under `⊥` is trivial. The stabiliser is a subgroup, so it is open as soon as it is
  -- a neighbourhood of `1`.
  refine ⟨by simp, isOpen_of_mem_nhds _ (g := 1) ?_⟩
  let f : H × H → G := fun p ↦ p.1⁻¹ * p.2
  -- For `(k, q)` near `(1, p)` the element `(f q)⁻¹ * f (q * k)` is near `1`, so it fixes `x`.
  have h_local (p : H × H) :
      ∀ᶠ z : (H × H) × H × H in 𝓝 (1, p), ρ (f (z.2 * z.1)) x = ρ (f z.2) x := by
    have h_cont : Continuous fun z : (H × H) × H × H ↦ (f z.2)⁻¹ * f (z.2 * z.1) := by fun_prop
    filter_upwards [h_cont.tendsto' (1, p) 1 (by simp) (IsSmoothRep.eventually_fixed (ρ := ρ) x)]
      with z hz
    rwa [← ρ.inv_apply_eq_iff, ← Module.End.mul_apply, ← map_mul]
  -- By compactness one neighbourhood of `1` serves for all `q`.
  exact (isCompact_univ.eventually_forall_of_forall_eventually fun p _ ↦ h_local p).mono
    fun k hk q ↦ hk q (Set.mem_univ q)

/-- The mean of `ρ` over a compact subgroup `H`: the mean of `ρ (a⁻¹ b)` over `(a, b) ∈ H × H`.
Invariance of class integrals under right translation (`classIntegral_map_mul_right`) then gives
both sides: right translation in `a` multiplies `a⁻¹ b` on the left, and in `b` on the right. -/
@[irreducible] def compactMean : Module.End ℂ V where
  toFun x := classIntegral ⊥ ⊤ fun p : H × H ↦ ρ (p.1⁻¹ * p.2) x
  map_add' x y := by
    rw [← classIntegral_add (orbit_mem_smoothInvariants ρ H x) (orbit_mem_smoothInvariants ρ H y)]
    simp only [map_add, Pi.add_def]
  map_smul' c x := classIntegral_map_mul_right (DistribSMul.toAddMonoidHom V c) 1
    (orbit_mem_smoothInvariants ρ H x) (by simp)

variable {ρ H}
/-- An additive map `L` applied to the mean of `x` over `H` is the mean of
`L (ρ (h⁻¹ a⁻¹ b k) x)` over `(a, b) ∈ H × H`, for any `h, k ∈ H`. -/
lemma map_compactMean (L : V →+ W) (h k : H) {F : H × H → W}
    (hF : ∀ p : H × H, F p = L (ρ ((p.1 * h)⁻¹ * (p.2 * k)) x)) :
    L (compactMean ρ H x) = classIntegral ⊥ ⊤ F := by
  unfold compactMean
  exact (classIntegral_map_mul_right L (h, k) (orbit_mem_smoothInvariants ρ H x) hF).symm

/-! ### Properties of the mean -/

/-- The mean over `H` of any vector is fixed by `H`. -/
@[simp] lemma apply_compactMean {h : G} (hh : h ∈ H) (x : V) :
    ρ h (compactMean ρ H x) = compactMean ρ H x :=
  calc _ = classIntegral ⊥ ⊤ fun p : H × H ↦ ρ (p.1⁻¹ * p.2) x :=
        map_compactMean (ρ h).toAddMonoidHom ⟨h, hh⟩ 1 (by simp)
    _ = compactMean ρ H x := (map_compactMean (.id V) 1 1 (by simp)).symm

/-- Vectors in one `H`-orbit have the same mean over `H`. -/
@[simp] lemma compactMean_apply {h : G} (hh : h ∈ H) (x : V) :
    compactMean ρ H (ρ h x) = compactMean ρ H x :=
  calc _ = classIntegral ⊥ ⊤ fun p : H × H ↦ ρ (p.1⁻¹ * p.2) (ρ h x) :=
        map_compactMean (.id V) 1 1 (by simp)
    _ = compactMean ρ H x := (map_compactMean (.id V) 1 ⟨h, hh⟩ (by simp)).symm

/-- A semilinear map `φ` that takes the value `c` on the whole `H`-orbit of `x` takes the value `c`
at the mean of `x` over `H`. -/
lemma map_compactMean_of_const {σ : ℂ →+* ℂ} (φ : V →ₛₗ[σ] W) {c : W}
    (h_const : ∀ k ∈ H, φ (ρ k x) = c) : φ (compactMean ρ H x) = c :=
  calc φ (compactMean ρ H x) = classIntegral ⊥ ⊤ fun _ : H × H ↦ c :=
        map_compactMean φ.toAddMonoidHom 1 1 fun p ↦ (h_const _ (by simp [mul_mem])).symm
    _ = classSum ⊥ ⊤ fun _ : H × H ↦ c := classIntegral_eq_classSum fun k _ ↦ by simp
    -- There is a single double coset, and its weight is `1`.
    _ = c := by simp [classSum, finsum_unique]

@[simp] lemma compactMean_eq_self (x : V) (hx : x ∈ levelSpace ρ H 1) : compactMean ρ H x = x :=
  map_compactMean_of_const .id fun k hk ↦ by simpa using hx ⟨k, hk⟩

end New

end CompactMean

/-!
## Sums over coset representatives

`New.sum_mul_out`: for `H` of finite index in `G` and `f` right `H`-invariant, the sum of `f` over
the chosen representatives `q.out` of the cosets `q` equals the sum of `f (a * q.out)`.
-/

/-!
## Commutation, integrality and a bound for class sums

Under `New.HasFiniteType`, the class sum commutes with a second class sum and with multiplication by
a constant.
-/

namespace New

open _root_.GRHReadable.New.HasFiniteType _root_.GRHReadable.Finset _root_.Finset _root_.Nat _root_.Finset.Nat

variable {G G' W W' : Type*} [Group G] [Group G'] {Γ K : Subgroup G} {Γ' K' : Subgroup G'}
  [AddCommGroup W] [Module ℚ W] [TopologicalSpace G] [TopologicalSpace G'] [HasFiniteType Γ K]
  [HasFiniteType Γ' K'] {A : Type*} [Ring A] [Algebra ℚ A]

@[simp] lemma classSum_mul (a : A) (f : G → A) :
    classSum Γ K f * a = classSum Γ K fun g : G ↦ f g * a := by
  simp only [classSum, finsum_eq_sum_of_fintype, sum_mul, smul_mul_assoc]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopology𝔸f _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.toAdele_half_add_half _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.New.volume_selfAdjointCodifferent_one _root_.GRHReadable.New.volume_Ô _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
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

open _root_.GRHReadable.New _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Pointwise _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Cohomology _root_.WithZero _root_.Valuation _root_.Nat _root_.IsScalarTower _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.IsLocalRing _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.IsGaloisGroup
variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

namespace New.Cohomology

/-! ### The centre of a valuation subring -/

variable (A) in
/-- The image in `Ω` of an integer of `K` lies in every valuation subring `A` of `Ω`: it is
integral over `ℤ`, and a valuation subring is integrally closed. -/
theorem algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap K Ω x ∈ A :=
  Subring.isIntegrallyClosedIn_iff.mp inferInstance x.prop.algebraMap.tower_top

/-- The centre of the valuation subring `A` on `K`: the ideal of those integers of `K` whose image
in `Ω` lies in the maximal ideal of `A`. -/
def centrePrime (K : Type*) [Field K] [Algebra K Ω] (A : ValuationSubring Ω) : Ideal (𝓞 K) :=
  (maximalIdeal A).comap
    (((algebraMap K Ω).comp (algebraMap (𝓞 K) K)).codRestrict A (algebraMap_ringOfIntegers_mem A))

lemma mem_centrePrime {x : 𝓞 K} : x ∈ centrePrime K A ↔ valuationVia K A x < 1 :=
  A.valuation_lt_one_iff _

end New.Cohomology namespace New

instance instIsPrimeRingOfIntegersCentrePrime : (centrePrime K A).IsPrime := .comap _

variable {v v' : FinPlace K} (h : IsPlaceOver A v)
  {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

namespace IsPlaceOver

/-! ### Properties of a valuation subring over a prime -/

/-- As `v` is maximal, `A` lies over `v` as soon as its centre contains `v`. -/
theorem of_le_centrePrime [NumberField K]
    (h_le : v.asIdeal ≤ centrePrime K A) : IsPlaceOver A v := by
  -- The maximal ideal `v` lies in the proper ideal `centrePrime K A`, so the two are equal.
  have h_eq : v.asIdeal = centrePrime K A := v.isMaximal.eq_of_le IsPrime.ne_top' h_le
  exact fun x ↦ by rw [h_eq, mem_centrePrime]

/-- If `A` lies over `v`, its valuation restricted to `K` is equivalent to the `v`-adic one. -/
lemma isEquiv [NumberField K] (h : IsPlaceOver A v) :
    (A.valuation.comap (algebraMap K Ω)).IsEquiv (v.valuation K) := by
  -- The pullback of `A` to `K` is proper and contains the local ring of `v`, which is a maximal
  -- proper valuation subring of `K`; so the two are equal.
  -- An integer of `K` lies in `v` exactly when it is `0` in `Ω` or its inverse is not in `A`.
  have h_mem_iff (y : 𝓞 K) :
      y ∈ v.asIdeal ↔ algebraMap K Ω y = 0 ∨ (algebraMap K Ω y)⁻¹ ∉ A :=
    (h y).symm.trans A.mem_nonunits_iff_or
  have h_le : v.valuationSubringAtPrime K ≤ A.comap (algebraMap K Ω) := by
    -- A denominator `s ∉ v` has its inverse in `A`, so the fraction `a / s` lies in `A`.
    rintro _ ⟨a, s, hs, rfl⟩
    have hs_inv : (algebraMap K Ω s)⁻¹ ∈ A := by simp_all [Ideal.primeCompl]
    simp_all [mul_mem, algebraMap_ringOfIntegers_mem]
  -- If the pullback were all of `K`, no nonzero integer would be a nonunit of `A`, so `v = 0`.
  have h_ne : A.comap (algebraMap K Ω) ≠ ⊤ := fun h_top ↦ by
    refine v.ne_bot ((Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_)
    have h_in : (algebraMap K Ω y)⁻¹ ∈ A := by
      simpa using SetLike.ext_iff.mp h_top (y : K)⁻¹
    simpa [h_in] using (h_mem_iff y).mp hy
  have h_eq : v.valuationSubringAtPrime K = A.comap (algebraMap K Ω) :=
    ValuationSubring.eq_of_le_of_ne_top _ h_le h_ne
  simp [isEquiv_iff_valuationSubring, ← v.valuationSubringAtPrime_eq_valuationSubring,
    SetLike.ext_iff, h_eq]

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

variable {E : Type*} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F)

/-! ### The prime induced by an embedding -/

/-- The prime of `E` induced by an embedding `σ : E →+* F` into an ultrametric normed field over
`ℚ_p`: the centre on the integers of `E` of the valuation ring `{x : E | ‖σ x‖ ≤ 1}`. An integer `x`
of `E` lies in it exactly when `‖σ x‖ < 1` (`New.mem_placeOfEmb`). -/
def placeOfEmb : FinPlace E where
  asIdeal := Cohomology.centrePrime E (valuation.comap σ).valuationSubring
  isPrime := Ideal.IsPrime.comap _
  ne_bot h_bot := by
    -- The centre is not zero: it contains `p ≠ 0`, as `‖p‖ < 1`.
    have h_norm_p : valuation.comap σ (p : E) < 1 := by
      simpa [← NNReal.coe_lt_coe] using norm_p_lt_one
    have h_mem : (p : 𝓞 E) ∈ Cohomology.centrePrime E (valuation.comap σ).valuationSubring :=
      (mem_maximalIdeal_iff E (valuation.comap σ)).mpr h_norm_p
    exact NeZero.ne (p : 𝓞 E) (h_bot.le h_mem)

omit [CharZero F] in
/-- The valuation `‖σ ·‖` on `E` is equivalent to the valuation of `E` at the prime
`New.placeOfEmb σ`. -/
lemma isEquiv_placeOfEmb : (valuation.comap σ).IsEquiv ((placeOfEmb σ).valuation E) :=
  (isEquiv_valuation_valuationSubring _).trans (IsPlaceOver.of_le_centrePrime le_rfl).isEquiv

omit [CharZero F] in
@[simp]
lemma mem_placeOfEmb (x : 𝓞 E) : x ∈ (placeOfEmb σ).asIdeal ↔ ‖σ x‖ < 1 :=
  mem_maximalIdeal_iff E (valuation.comap σ)

attribute [irreducible] placeOfEmb

omit [CharZero F] in
/-- The prime `New.placeOfEmb σ` contains `p`, as `‖p‖ < 1` in `F`. -/
@[simp high]
lemma natCast_mem_placeOfEmb : (p : 𝓞 E) ∈ (placeOfEmb σ).asIdeal := by simp [norm_p_lt_one]

/-- The subfield `ℚ_p(σ E)` of `F` generated over `ℚ_p` by the image of `σ` is finite over `ℚ_p`. -/
instance instFiniteDimensionalPadicSubtypeMemIntermediateFieldAdjoinRangeCoeRingHom_solutions : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range σ)) := by
  -- The degree of `ℚ_p(σ E)` over `ℚ_p` is at most that of `σ E` over `ℚ`, which is finite.
  let σE : IntermediateField ℚ F := σ.toRatAlgHom.fieldRange
  have h_finite : FiniteDimensional ℚ σE :=
    σ.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  exact rank_lt_aleph0_iff.mp
    ((σE.adjoin_rank_le_of_isAlgebraic_right ℚ_[p]).trans_lt (rank_lt_aleph0 ℚ σE))

/-! ### Extension to the completion and to finite adeles -/

/-- Let `F` be an ultrametric normed field of characteristic 0 that is a normed `ℚ_p`-algebra, not
necessarily complete. Let `σ` be an embedding of the number field `E` into `F`, and let
`New.placeOfEmb σ` be the prime of `E` made of the integers `x` with `‖σ x‖ < 1`. Then `σ` extends
to a continuous ring homomorphism `φ` on the completion of `E` at that prime. Its values lie in the
subfield `ℚ_p(σ E)` of `F`, and `‖φ x‖ ≤ ‖φ y‖` holds exactly when `v x ≤ v y` for the valuation
`Valued.v` of the completion. The chosen extension is `New.placeOfEmbExtension σ`. -/
lemma exists_placeOfEmb_extension :
    ∃ φ : LocField (placeOfEmb σ) →+* F,
      Continuous φ ∧
      (∀ x : E, φ (algebraMap E (LocField (placeOfEmb σ)) x) = σ x) ∧
      (∀ x : LocField (placeOfEmb σ), φ x ∈ adjoin ℚ_[p] (Set.range σ)) ∧
      (valuation.comap φ).IsEquiv Valued.v := by
  -- The field `L = ℚ_p(σ E)` is finite over `ℚ_p`, hence complete. The map `σ : E → L` is uniformly
  -- continuous for the norm of the place `placeOfEmb σ`, so it extends from `E` to the completion.
  set L : IntermediateField ℚ_[p] F := adjoin ℚ_[p] (Set.range σ)
  have h_complete : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  let σL : E →+* L := σ.codRestrict L fun x ↦ subset_adjoin _ _ ⟨x, rfl⟩
  -- The norm of the completion and `‖σ ·‖` order the elements of `E` alike.
  have h_place_equiv : (place (algebraMap E (LocField (placeOfEmb σ)))).IsEquiv (place σ) := by
    intro x y
    simpa [Valued.toNormedField.norm_le_iff, v_algebraMap_eq_valuation, ← coe_le_coe]
      using (isEquiv_placeOfEmb σ).symm x y
  -- Equivalent absolute values are powers of each other.
  obtain ⟨c, hc_pos, h_pow⟩ : ∃ c : ℝ, 0 < c ∧
      (fun x : E ↦ ‖algebraMap E (LocField (placeOfEmb σ)) x‖ ^ c) = fun x : E ↦ ‖σ x‖ :=
    AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h_place_equiv
  -- Give `E` the norm of the completion. As `‖σ x‖ = ‖x‖ ^ c`, the map `σL` is uniformly
  -- continuous.
  let seminormed_E : SeminormedRing E :=
    SeminormedRing.induced E (LocField (placeOfEmb σ)) (FinitePlace.embedding (placeOfEmb σ))
  have h_unif : UniformContinuous σL := uniformContinuous_of_tendsto_zero
    (squeeze_zero_norm (fun x ↦ (congrFun h_pow x).ge)
      (tendsto_norm_zero.rpow_const_nhds_zero hc_pos))
  -- The uniform structure of `E` is induced from the completion.
  have h_inducing : IsUniformInducing (algebraMap E (LocField (placeOfEmb σ))) := ⟨rfl⟩
  have h_dense : DenseRange (algebraMap E (LocField (placeOfEmb σ))) :=
    (placeOfEmb σ).denseRange_algebraMap E
  let φ : LocField (placeOfEmb σ) →+* L := extendRingHom h_inducing h_dense h_unif
  have hφ_cont : Continuous φ :=
    (uniformContinuous_uniformly_extend h_inducing h_dense h_unif).continuous
  have hφ_ext (x : E) : (φ (algebraMap E (LocField (placeOfEmb σ)) x) : F) = σ x := by
    simp [φ, σL, extendRingHom, extend_eq, h_unif.continuous]
  -- The relation `‖σ x‖ = ‖x‖ ^ c` passes to the completion by density.
  have hφ_norm : ∀ y : LocField (placeOfEmb σ), ‖(φ y : F)‖ = ‖y‖ ^ c :=
    h_dense.eq (fun x ↦ (congrArg norm (hφ_ext x)).trans (congrFun h_pow x).symm) hφ_cont.norm
      (continuous_norm.rpow_const fun _ ↦ .inr hc_pos.le)
  refine ⟨(algebraMap L F).comp φ, continuous_subtype_val.comp hφ_cont, hφ_ext,
    fun x ↦ (φ x).prop, fun x y ↦ ?_⟩
  -- `‖φ x‖ ≤ ‖φ y‖` holds iff `‖x‖ ^ c ≤ ‖y‖ ^ c`, iff `‖x‖ ≤ ‖y‖`, iff `v x ≤ v y`.
  simp [← coe_le_coe, hφ_norm, Real.rpow_le_rpow_iff, hc_pos, Valued.toNormedField.norm_le_iff]

/-- The extension of `σ` to the completion of `E` at the prime `New.placeOfEmb σ`, chosen by
`New.exists_placeOfEmb_extension`: continuous, extending `σ`, with values in `ℚ_p(σ E)`. -/
def placeOfEmbExtension : LocField (placeOfEmb σ) →+* F := (exists_placeOfEmb_extension σ).choose

lemma continuous_placeOfEmbExtension : Continuous (placeOfEmbExtension σ) :=
  (exists_placeOfEmb_extension σ).choose_spec.1

lemma placeOfEmbExtension_algebraMap (x : E) :
    placeOfEmbExtension σ (algebraMap E (LocField (placeOfEmb σ)) x) = σ x :=
  let ⟨_, h_ext, _⟩ := (exists_placeOfEmb_extension σ).choose_spec
  h_ext x

/-- The extension of `σ` to the finite adeles of `E`: take the component at the prime
`New.placeOfEmb σ`, then apply `New.placeOfEmbExtension σ`. -/
def adeleExtension : 𝔸f E →+* F :=
  (placeOfEmbExtension σ).comp (evalAt (placeOfEmb σ))

@[simp]
lemma adeleExtension_algebraMap (x : E) : adeleExtension σ x = σ x :=
  placeOfEmbExtension_algebraMap σ x

@[fun_prop]
lemma continuous_adeleExtension : Continuous (adeleExtension σ) :=
  (continuous_placeOfEmbExtension σ).comp (by fun_prop)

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
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp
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

namespace New.DiscreteUnits

variable {Ω Γ K : Type*} [Field Ω] (x : DiscreteUnits Ω)
  (a : Ω) [Group Γ] [Field K] [Algebra K Ω] [MulSemiringAction Γ Ω] [SMulCommClass Γ K Ω]

@[ext]
lemma ext {x y : DiscreteUnits Ω} (h : x.toMul.val = y.toMul.val) : x = y := Units.ext h

/-- A non-zero element a of the field Ω, viewed as an element of the additively written
multiplicative group `New.DiscreteUnits` Ω. -/
def ofNeZero (ha : a ≠ 0) : DiscreteUnits Ω := Units.mk0 a ha

@[simp]
theorem val_ofNeZero (ha : a ≠ 0) : ((ofNeZero a ha).toMul : Ω) = a := rfl

@[simp]
lemma val_unitsRep (g : Γ) : (unitsRep g x).toMul.val = g • x.toMul := rfl

@[simp]
lemma val_ofBase (a : Additive Kˣ) :
    ((ofBase Γ Ω a : DiscreteUnits Ω).toMul : Ω) = algebraMap K Ω (a.toMul : K) :=
  rfl

end New.DiscreteUnits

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

/-!
## Symbols of cyclic extensions and norms

Let `χ : Γ → ℚ/ℤ` be a continuous character with kernel `U`. The proofs use Hilbert's Theorem 90
(`New.hilbert90_unitsRep`) for `U` and Shapiro's lemma.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.Defs
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Twisted norms, matching pairs and base change maps for unitary groups

This file sets up base change for unitary groups along a ring endomorphism `σ` of finite order.
Finally it defines the Galois action on `New.Gf E' n` and the base change map from the finite adelic
unitary group `New.Gf E n`, the matrices `g` over the finite adeles with `gᴴ g = 1`, for an
extension `E'/E` of CM fields.

## Main definitions and results

* `New.twistedNorm`: the twisted norm `δ · τ δ ⋯ τ^(p-1) δ` in a monoid. `New.twistedNorm_conj`
  shows that twisted conjugation of `δ` conjugates the norm. `New.twistedNorm_mem` and
  `New.map_twistedNorm` show that it respects stable subgroups and equivariant maps.
* `New.IsTameAtLevel`: the conditions on a ring endomorphism `σ` and a level `m` under which descent
  works.
* `New.IsRootQuotient`, `New.IsNormRoot`: a polynomial `z`, depending only on the characteristic
  polynomial of `γ`, that gives a candidate `a = z(γ) / z(γ)ᴴ` for an element of norm `γ`.
* `New.IsMatchingPair`: `φ` is invariant under twisted conjugation by `K`, and `f` and `φ` match
  point by point along `γ ↦ a`.
* `New.CocyclesSplit`: the cocycles in `K` are coboundaries on the support of `u`.
* `New.baseChangeGf`: the map `Gf E n → Gf E' n` induced by the inclusion of finite adeles.

Notions from other files:
* `New.U J`: the unitary group of a matrix `J` over a commutative ring with involution, the `g` in
  `GL_n(R)` with `gᴴ J g = J`. In this file `J = 1`.
* `New.U.map`: for a ring homomorphism `f` commuting with the involutions and carrying `J` to `J'`,
  the homomorphism `U(J) → U(J')` applying `f` to each entry.
* `New.FinPlace E`: the finite places of a number field `E`. For a finite place `u`, `u.comap f` is
  the place below `u` along a ring homomorphism `f`, and `u.below E` is the place of `E` below `u`.
* `New.adeleMap`: for an embedding of number fields, the induced ring homomorphism of finite adeles.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

namespace New

/-! ## Twisted norms, tame actions and profinite rings -/

section TwistedNorm

variable {G R n M Γ : Type*} [Group G] [Monoid M] [Monoid Γ] [CommRing R] [Fintype n]
  [DecidableEq n] (τ : M →* M) (σ : R →+* R) (p : ℕ) [StarRing R]

/-- The twisted norm `δ · τ(δ) ⋯ τ^{p−1}(δ)` of `δ` in a monoid `M`: the product, in order, of the
first `p` iterates `τ^[i] δ`. Here `τ : M → M` is any map. -/
@[local simp]
def twistedNorm (τ : M → M) (p : ℕ) (δ : M) : M := ((List.range p).map fun i ↦ τ^[i] δ).prod

/-- A monoid homomorphism `e` that intertwines `τ` on `Γ` with `σ` on `M` (`e (τ δ) = σ (e δ)`)
carries twisted norms for `τ` to twisted norms for `σ`. -/
lemma map_twistedNorm {σ : M → M} {τ : Γ → Γ} (e : Γ →* M)
    (h_comm : ∀ δ : Γ, e (τ δ) = σ (e δ)) (p : ℕ) :
    ∀ δ : Γ, e (twistedNorm τ p δ) = twistedNorm σ p (e δ) := by
  intro δ
  -- `e` intertwines every iterate of the two maps, hence each factor of the product.
  have h_iterate (i : ℕ) : e (τ^[i] δ) = σ^[i] (e δ) := Function.Semiconj.iterate_right h_comm i δ
  simp only [twistedNorm, map_list_prod, List.map_map, Function.comp_def, h_iterate]

/-- Splitting off the first factor of the twisted norm, for the monoid endomorphism `τ`. -/
lemma twistedNorm_succ' (δ : M) : twistedNorm τ (p + 1) δ = δ * τ (twistedNorm τ p δ) := by
  -- The factors after `δ` form the twisted norm of `τ δ`, which is `τ` of the twisted norm of `δ`.
  have h_tail : twistedNorm τ (p + 1) δ = δ * twistedNorm τ p (τ δ) := by
    simp [twistedNorm, List.range_succ_eq_map, Function.comp_def, Function.iterate_succ_apply]
  rw [h_tail, map_twistedNorm τ (fun x : M ↦ rfl) p δ]

end TwistedNorm

/-!
## Matching pairs and split cocycles

This section states when test functions on a set `A` (a unitary group over the base, mapped by `j`)
and on the unitary group over `R` match in base change. Here `σ` is a ring endomorphism of `R` that
commutes with `star`. `New.U.mapEnd h` is the action of `σ` on the unitary group, `New.twistedNorm`
is the twisted norm of length `q`, and `u : R` selects the places concerned. "The support of `u`"
means where `u` is `1`, as for an idempotent, though nothing here assumes `u * u = u`. The
conditions multiply by `u` or by `1 - u`.
-/

/-! ## Base change and Galois action on finite adelic points -/

section BaseChangePoints

open _root_.Nat _root_.Function _root_.NumberField

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : Type*} [Fintype n] [DecidableEq n] (σ : Gal(E'/E))

omit [NumberField E] [NumberField E'] [IsCMField E'] in
/-- Moving a finite place `u` of `E'` by `σ ∈ Gal(E'/E)` does not change the place of `E`
below it. -/
@[simp]
lemma below_comap (u : FinPlace E') : (u.comap σ : FinPlace E').below E = u.below E := by
  -- Restricting along `σ` and then to `E` is, by definition, restricting along the composite,
  -- and `σ` fixes `E`.
  show u.comap ((σ : E' →+* E').comp (algebraMap E E')) = u.comap (algebraMap E E')
  exact congrArg u.comap σ.toAlgHom.comp_algebraMap

end BaseChangePoints

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MatrixPolynomials
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Minors, polynomials of matrices and twisted norms

This file contains general lemmas on matrices over commutative rings, and three definitions used
elsewhere: a minor of a matrix of variables, a non-degeneracy condition on a trace form and a
freeness condition on a family of integers.

## Main definitions and results

* `New.Rows.variableMinor_ne_zero`: a minor of a matrix of variables with distinct rows and distinct
  columns is not zero.
* `New.IsTraceNondeg r`: the trace form is non-degenerate on the span of the matrices `r g`.
* `New.HasNoSmallRelations e`: here `e : Fin n → ℤ`, with `n` a natural number. A sum of at most
  `(n + 1) ^ 2` of the integers `e i`, together with the number of terms, determines how often each
  `e i` occurs.
* `New.det_eval_eq_zero_iff_not_linearIndependent`: over a field, finitely many functions
  `v j : X → k` are linearly dependent if and only if all the determinants `det (v j (x i))` vanish.
* `New.charpoly_dvd_charpoly_aeval_comp`, `New.isUnit_aeval_iff_isCoprime`: the characteristic
  polynomial of `Y` divides that of `q(Y)` composed with `q`, and `z(Y)` is invertible iff `z` is
  coprime to the characteristic polynomial of `Y`.
* `New.exists_gl_map_eq_of_fixed`: an invertible matrix fixed by `σ` lifts along any injective
  ring map whose image contains the fixed points of `σ`.

Notions from other files:
* `New.twistedNorm τ p δ`: the product `δ · τ(δ) ⋯ τ^(p-1)(δ)` in a monoid `M`, for `τ : M → M`.
-/

/-! ## A nonvanishing minor of the matrix of variables -/

section LetterMinor

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial

variable {Φ : Type*} {l : Type*} {n n' : Type*} [Fintype l] [DecidableEq l]

/-- The minor `det (X (τ, i a, j b))`, with `a b : l`, of the matrix of variables attached to `τ`,
taken in the rows `i` and the columns `j`. -/
noncomputable def New.Rows.variableMinor (τ : Φ) (i : l → n') (j : l → n) :
    MvPolynomial (Φ × n' × n) ℂ :=
  (of fun a b : l ↦ (X (τ, i a, j b) : MvPolynomial (Φ × n' × n) ℂ)).det

/-- If the row indices `i` and the column indices `j` are injective, then the determinant
`variableMinor τ i j` of the matrix of variables `X (τ, i a, j b)` is a nonzero polynomial. -/
@[simp↓]
lemma New.Rows.variableMinor_ne_zero (τ : Φ) (i : l → n') (j : l → n) (hi : i.Injective)
    (hj : j.Injective) : variableMinor τ i j ≠ 0 := by
  -- The minor is the generic determinant, which is not zero, with variables renamed injectively.
  let f : l × l → Φ × n' × n := fun x ↦ (τ, x.map i j)
  have hf : f.Injective := (Prod.mk_right_injective τ).comp (hi.prodMap hj)
  have h_rename : variableMinor τ i j = rename f (mvPolynomialX l l ℂ).det := by
    simp [det_apply, variableMinor, f]
  rw [h_rename, map_ne_zero_iff _ (rename_injective f hf)]
  exact det_mvPolynomialX_ne_zero l ℂ

end LetterMinor

/-! ## Trace forms, free integers and vanishing minors -/

/-!
## Polynomials evaluated at matrices, fixed matrices and twisted norms

`New.star_aeval`, `New.map_aeval_matrix` and `New.aeval_semiconj` say that `z(Y)` is compatible
with star, with ring maps and with intertwining matrices.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.Finset _root_.Finset _root_.Algebra

variable {R S n m : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] {σ : S →+* S}
  [Fintype m] {ψ : R →+* S} {c : Matrix m n R} {x Y : Matrix n n R}

/-- Let `δ = diagGL d` be the invertible diagonal matrix with unit entries `d i`. Its twisted norm
`δ · σ(δ) ⋯ σ^(p-1)(δ)`, with `σ` acting on entries, is diagonal with entries
`∏ l ∈ range p, (σ ^ l) (d i)`. -/
@[simp]
lemma twistedNorm_diagGL {σ : R →+* R} (d : n → Rˣ) (p : ℕ) :
    ((twistedNorm (GeneralLinearGroup.map σ) p (diagGL d) : GL n R) : Matrix n n R) =
      diagonal fun i : n ↦ ∏ l ∈ range p, (σ ^ l) (d i : R) := by
  induction p with
  | zero => simp [twistedNorm]
  | succ p ih =>
    have h_prod (a : R) : ∏ l ∈ range (p + 1), (σ ^ l) a = a * σ (∏ l ∈ range p, (σ ^ l) a) := by
      simp [prod_range_succ', Function.iterate_succ_apply', mul_comm]
    rw [twistedNorm_succ', Units.val_mul, GeneralLinearGroup.val_map_apply, ih, coe_diagGL,
      diagonal_map (map_zero σ), diagonal_mul_diagonal]
    simp only [h_prod]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Hilbert90.TameActions
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hilbert 90 for GL_n and units under tame actions on Artinian, finite or profinite rings

This file gives versions of Hilbert's theorem 90, with congruence conditions, for a ring
endomorphism `σ` of finite order of a finite, Artinian or profinite ring. It proves Hilbert 90 for
`GL n` and for units at level `m`, and the surjectivity of the norm onto fixed units `≡ 1 mod m`.
`New.IsTameAtLevel σ p m` means: `σ ^ p = 1` with `0 < p`, `σ m = m`, some element has trace `1`
modulo `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not containing `m`.
`New.IsProfiniteRing R` means: every sequence `x` has a unique `L` with `x N ≡ L` modulo each
natural number `M ≠ 0`, for `N` in a set of the hyperfilter.
`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ` of `δ` in a monoid.

## Main definitions and results

* `New.IsTameAtLevel.hilbert90_gl`, `New.IsTameAtLevel.hilbert90_unit`: a cocycle `≡ 1 mod m` is a
  coboundary of an element `≡ 1 mod m`, for `GL n` and for units.
* `New.IsTameAtLevel.exists_prod_range_pow_apply_eq`: a fixed unit `≡ 1 mod m` is the norm of a unit
  `≡ 1 mod m`.
* `New.IsProfiniteRing.exists_algHom_semiconj`, `New.IsProfiniteRing.finite_quotient_natCast`,
  `New.isTameAtLevel_quotientNatMap`, bundled in
  `New.IsTameAtLevel.exists_algHom_semiconj_quotientNatMap`: a limit map from the finite quotients
  `R ⧸ (N !)` reduces the profinite case to the finite one.

## Relation to the literature

Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence level.
This is done over Artinian, finite or profinite rings, where the action need only be free away from
an invariant element m and have an element of trace one modulo m. Cocycles, coboundaries and units
are congruent to 1 modulo m. Source: A. Speiser 1919;
J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison, A. Rosenberg,
Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the norm on O[γ],
P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013, Lemma 2.2.
-/

section TameDescent

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.MulEquiv _root_.Algebra _root_.Ideal.Algebra

namespace New

variable {R n B V : Type*} [CommRing R] [CommRing B] [Fintype n] [DecidableEq n]
  {σ : R →+* R} {p : ℕ} {m x : R} {θ : B →+* B} [AddCommGroup V] [Module R V]

/-! ### The five conditions of a tame action -/

/-! ### Norms, traces and examples of tame actions -/

/-- If `τ` sends each `a i` to `a (i + 1)` and `a p = a 0`, then `τ` fixes the product of the
`a i` with `i < p`. -/
@[to_additive fixed_sum /-- If `τ` sends each `a i` to `a (i + 1)` and `a p = a 0`, then `τ` fixes
the sum of the `a i` with `i < p`. -/]
lemma map_prod_range_eq_self_of_periodic {M : Type*} [CommMonoid M] (τ : M →* M) (a : ℕ → M)
    (h_period : a p = a 0) (h_succ : ∀ i : ℕ, a (i + 1) = τ (a i)) :
    τ (∏ i ∈ range p, a i) = ∏ i ∈ range p, a i := by
  -- `τ` shifts the factors cyclically.
  cases p with
  | zero => simp
  | succ p =>
    calc
      τ (∏ i ∈ range (p + 1), a i) = ∏ i ∈ range (p + 1), a (i + 1) := by
        simp only [map_prod, h_succ]
      _ = (∏ i ∈ range p, a (i + 1)) * a (p + 1) := prod_range_succ _ p
      _ = ∏ i ∈ range (p + 1), a i := by rw [h_period, prod_range_succ']

/-! ### Profinite rings -/

/-! ### Passing to finite quotients and descent at a prime -/

/-! ### Hilbert 90 and norms at level `m` -/

end New

end TameDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of U(1) of a CM field: existence, weights and conjugates

This file studies characters of the idele group and of the unitary group `U(1)` of a CM field `E`.
Here `U(1)(𝔸)` is `unitary (𝔸 E)`, the group of adeles `u` with `u ū = 1`, and `(u : 𝔸 E).fst` and
`(u : 𝔸 E).snd` are the archimedean and finite components of `u`. `New.integralU1 S` denotes the
points with integral finite part that are 1 modulo the places of a finite set `S`. `μ.HasWeight e ψ`
says that `μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for integral `u` and that `ψ_w = 1` for almost
all `w`.

## Main definitions and results

* `New.AutChar`: continuous unitary characters of `U(1)(𝔸) = {u | u ū = 1}` trivial on the elements
  that come from `E`.
* `New.AdelicU1ClassGroup`, `New.finite_u1_classGroup`: the class group of level `S`, the quotient
  of `U(1)(𝔸)` by the join of the rational points `New.rationalU1` and `New.integralU1 S`, is
  finite.
* `New.AutChar.exists_hasWeight_of_prod_eq_one`: a character of weight `e` and tame part `ψ` exists
  if the formula defining `μ.HasWeight e ψ` is trivial on the integers of `E` of norm one (these
  integers are roots of unity, by `New.pow_torsionOrder_eq_one`).
* `New.AutChar.tameChars`, `New.AutChar.exists_mem_tameChars`,
  `New.AutChar.exists_classGroup_char_eq_of_hasWeight_zero`, `New.AutChar.finite_tameChars`: the
  characters of weight 0 and level `S` are those of the class group, and they are finitely many.
* `New.AutChar.finite_setOf_hasWeight`: there are finitely many characters of a given weight and
  tame part.
* `New.AutChar.HasWeight.exists_conj`: for an automorphism σ of ℂ that permutes the embeddings of
  the CM type, σ ∘ μ on points with archimedean component 1 extends to a character with permuted
  weight and tame part σ ∘ ψ.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the ring `𝔸f E` of
  finite adeles (whose units are the finite ideles): the adele ring of E when E is totally complex.
* `New.Ô`: The ring of finite adeles of E that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Hecke characters and characters of U(1), with base change

* `New.HeckeChar`: unitary Hecke characters, trivial on principal ideles.
-/

namespace New

variable (E : Type*) [Field E] [CMType E]
  (G : Type*) [Monoid G] [TopologicalSpace G]

@[simp]
lemma circleChar_inv_apply (χ : G →ₜ* Circle) (x : G) : χ⁻¹ x = (χ x)⁻¹ := rfl

/-- The group of continuous circle-valued characters of a topological monoid `G` that are trivial at
every `x` whose image under `f` lies in the diagonal copy of `E` in its adeles. -/
def charsTrivialOnPrincipal (f : G → 𝔸 E) : Subgroup (G →ₜ* Circle) where
  carrier := {χ : G →ₜ* Circle | ∀ x : G, f x ∈ toAdele.range → χ x = 1}
  mul_mem' hχ hχ' x hx := by simp [hχ x hx, hχ' x hx]
  one_mem' := by simp
  inv_mem' hχ x hx := by simp [hχ x hx]

/-- The group of unitary Hecke characters of E: continuous circle-valued characters of the idele
group trivial on principal ideles. -/
abbrev HeckeChar : Type _ := ↥(charsTrivialOnPrincipal E (𝔸 E)ˣ Units.val)

/-- The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of the CM
field E, trivial on elements coming from E. -/
abbrev AutChar : Type _ := ↥(charsTrivialOnPrincipal E (unitary (𝔸 E)) Subtype.val)

variable {E}
  {R : Type*} [CommMonoid R] [StarMul R] [TopologicalSpace R] [ContinuousMul R] [ContinuousStar R]

/-- The continuous homomorphism x ↦ x/x̄ from the units of a commutative topological monoid R
with involution to the elements u with uū = 1. -/
def divStar : Rˣ →ₜ* unitary R where
  toMonoidHom :=
    MonoidHom.mk' (fun x ↦
        ⟨x * star ↑x⁻¹, (x.mul_inv_mem_unitary (star x)).2 (by simp [mul_comm])⟩) <| by
      simp
      grind
  continuous_toFun := by fun_prop

/-- If `μ` is trivial on the rational points of `U(1)`, then `x ↦ μ(x / x̄)` is trivial on the
rational ideles. -/
lemma comp_divStar_mem_charsTrivialOnPrincipal (μ : AutChar E) :
    μ.val.comp divStar ∈ charsTrivialOnPrincipal E (𝔸 E)ˣ Units.val := by
  rintro x ⟨y, hy⟩
  -- `x / x̄` is the image of `y / ȳ`
  refine μ.prop _ ⟨y / star y, (star x).eq_mul_inv_iff_mul_eq.mpr ?_⟩
  simp [← hy, ← map_mul, div_mul_cancel_of_imp]

/-- Base change: the homomorphism sending a character μ of U(1)(𝔸), trivial on rational points,
to the Hecke character x ↦ μ(x/x̄) of E. -/
@[simps! -isSimp]
def AutChar.baseChange : AutChar E →* HeckeChar E :=
  MonoidHom.mk' (fun μ ↦ ⟨μ.1.comp divStar, comp_divStar_mem_charsTrivialOnPrincipal μ⟩) fun _ _ ↦
    rfl

end New

/-!
## Rational and integral points of U(1) and its class group

* `New.integralU1`: the points with integral finite part that are 1 modulo each place of a finite
  set S; an open subgroup (`New.isOpen_integralU1`).
* `New.exists_snd_div_divStar_finIdeleIncl_eq_one`: by Hilbert 90, the finite part of every point is
  y / ȳ for a finite idele y.
* `New.exists_eq_mul_star`, `New.divStar_surjective`: Hilbert 90 for a field with an involution,
  and for the ideles.
-/

/-!
## Characters of given weight and tame part

* `New.AutChar.HasWeight.exists_pow_eq_prod`: a power of a value at a finite idele is algebraic,
  explicitly.
-/

/-! ## Galois conjugates of characters of U(1) -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.Basic
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

/-- The additive map sending a morphism β: F → G to the induced homomorphism
Ext^n(N,F) → Ext^n(N,G). -/
def H.pushHom : (F ⟶ G) →+ H N F n →+ H N G n :=
  AddMonoidHom.mk' (fun β : F ⟶ G ↦ push N β n) (by simp [push, mk₀_add])

/-! ### Fibre products, points and dense subfunctors -/

/-- For a subfunctor U of Y and φ: C' → C, the subfunctor U∘φ of Y∘φ. -/
def _root_.GRHReadable.CategoryTheory.Subfunctor.whisker : Subfunctor (φ ⋙ Y) where
  obj A := U (φ A)
  map f := U.map (φ.map f)

/-! ### Tests with rings: idempotents and Zariski descent -/

/-! ### Pointwise surjections, integer relations and products of coefficients -/

end New.Variety

end Defs

/-!
## Test rings, functors of points and locally constant coefficients

* `New.Variety.PointFunctor`, `New.Variety.pointsToBase`: spaces, and the map from the functor of
  points of a scheme over Spec R to h_R.
-/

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

/-- Two maps ℤ[Y] → F agree if they agree on every generator [y]. -/
lemma freeAb.hom_ext {z z' : freeAb Y ⟶ F}
    (h : ∀ (A : C) (y : Y.obj A), z A (.of y) = z' A (.of y) := by tauto) : z = z' := by
  ext A : 2
  -- at `A` both maps are additive maps out of a free abelian group, so generators decide
  exact AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ (h A))

/-! ### Cokernels and relative chains -/

/-- The cokernel of a map α: M → N of functors to abelian groups, formed objectwise: A ↦
N(A)/α(M(A)). -/
def abCoker : C ⥤ Ab where
  obj A := AddCommGrpCat.of (N.obj A ⧸ (α A).hom.range)
  map f := ofHom (QuotientAddGroup.map _ _ (N.map f).hom (by simp [LE.le, ← naturality_apply]))

/-- The quotient map N → coker α, sending an element of N(A) to its class modulo α(M(A)). -/
def abCoker.π : N ⟶ abCoker α where
  app A := ofHom (QuotientAddGroup.mk' (α A).hom.range)

/-- The quotient map `abCoker.π α` is an epimorphism. -/
instance instEpiFunctorAbπ : Epi (abCoker.π α) where
  left_cancellation f g h := by
    ext A ⟨x⟩
    -- the class of `x` is the value of `abCoker.π α` at `x`
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h A) x

/-- For a subfunctor `U` of a set-valued functor `Y`, the functor to abelian groups ℤ[Y]/ℤ[U], the
cokernel of the map ℤ[U] → ℤ[Y]. -/
def relFreeAb : C ⥤ Ab := abCoker (freeAb.map U.ι)

/-- For a subfunctor `U` of `Y`, the quotient morphism ℤ[Y] → ℤ[Y]/ℤ[U]. -/
def relFreeAb.π : freeAb Y ⟶ relFreeAb U := abCoker.π (freeAb.map U.ι)

/-- For `x ∈ Y(A)`, the class of the generator [x] in ℤ[Y(A)]/ℤ[U(A)]. -/
abbrev relFreeAb.mk {A : C} (x : Y.obj A) : (relFreeAb U).obj A := π U A (FreeAbelianGroup.of x)

variable {U α} {g : N ⟶ F}

/-- For `f : N ⟶ F` with `α ≫ f = 0`, the induced morphism `coker α ⟶ F` through which `f`
factors. -/
def abCoker.desc (f : N ⟶ F) (h : α ≫ f = 0) : abCoker α ⟶ F where
  app A :=
    ofHom (QuotientAddGroup.lift (α A).hom.range (f A).hom (by simp [LE.le, ← comp_app_apply, h]))
  naturality := by aesop (add simp abCoker)

/-- For a subfunctor `U` of `Y`, two maps ℤ[Y]/ℤ[U] → F agree if they agree on the class of every
generator [x]. -/
lemma relFreeAb.hom_ext {f g : relFreeAb U ⟶ F}
    (h : ∀ (A : C) (x : Y.obj A), f A (mk U x) = g A (mk U x) := by tauto) :
    f = g := by
  -- the quotient map ℤ[Y] → ℤ[Y]/ℤ[U] is an epimorphism, so it suffices to compare both maps after
  -- it, on generators
  exact (cancel_epi (abCoker.π (freeAb.map U.ι))).mp (freeAb.hom_ext h)

end New.Variety

end Representable

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.CategoryTheory.Functor _root_.DirectSum _root_.Function _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n : ℕ}
  {A : Type _} [Category A] (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ]
  {f : N ⟶ F} {R : Type*} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)}

/-! ### The pointwise tensor product and flat functors -/

/-- For homomorphisms f: A → A' and g: B → B' of abelian groups, the homomorphism f ⊗ g: A ⊗ B →
A' ⊗ B' of tensor products over ℤ. -/
abbrev abTensorMap {A B A' B' : Ab} (f : A ⟶ A') (g : B ⟶ B') :
    AddCommGrpCat.of (A ⊗[ℤ] B) ⟶ AddCommGrpCat.of (A' ⊗[ℤ] B') :=
  AddCommGrpCat.ofHom (TensorProduct.map f.hom.toIntLinearMap g.hom.toIntLinearMap).toAddMonoidHom

/-- The pointwise tensor product over ℤ of two functors from C to abelian groups, as a
bifunctor. -/
def abTensor : AbFunctor C ⥤ AbFunctor C ⥤ AbFunctor C :=
  curryObj
    { obj p :=
        { obj c := AddCommGrpCat.of (p.1.obj c ⊗[ℤ] p.2.obj c)
          map f := abTensorMap (p.1.map f) (p.2.map f) }
      map f := { app c := abTensorMap (f.1.app c) (f.2.app c) }
      map_id _ := by
        ext
        rfl
      map_comp _ _ := by
        ext
        rfl }

/-! ### Total cohomology and the Yoneda product -/

/-- A class x in Ext^n(N,F), as the element of the total group ⊕_m Ext^m(N,F) concentrated in
degree n. -/
abbrev _root_.GRHReadable.CategoryTheory.Abelian.Ext.toTotalH (x : H N F n) : TotalH N F :=
  DirectSum.of (H N F) n x

/-! ### External products -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.RelativeChains
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

lemma relFreeAb.mk_eq_zero {A : C} {x : V.obj A} (hx : x ∈ U A) : mk U x = 0 :=
  (eq_zero_iff _).2 ⟨of ⟨x, hx⟩, rfl⟩

/-! ### Locally zero functors, locally bijective maps and the transfer -/

namespace relFreeAb

/-- For `u : V' → V` carrying `U'` into `U`, the induced morphism `ℤ[V']/ℤ[U'] → ℤ[V]/ℤ[U]`. -/
def map : relFreeAb U' ⟶ relFreeAb U :=
  abCoker.desc (freeAb.map u ≫ π U) (freeAb.hom_ext fun A x ↦ mk_eq_zero (U := U) (h' A x.2))

@[simp]
lemma map_comp_map : map v h ≫ map u h' = map (v ≫ u) (by tauto) := hom_ext

end relFreeAb

end New.Variety

end RelativeChains

/-! ## Gluing relative classes over a finite cover and products of pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.Site
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.Function _root_.Module _root_.ExteriorAlgebra _root_.TrivSqZeroExt _root_.CommAlgCat _root_.Pi _root_.CategoryTheory.Pi

namespace New.Variety

set_option backward.isDefEq.respectTransparency false

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (m : M →ₛₗ[a] M')

/-! ### Semilinear maps on exterior algebras -/

variable {k : Type} [CommRing k] (ι : Type) [Fintype ι] [LinearOrder ι]

/-! ### Functors on pairs: square-zero extension and exterior algebra -/

variable {ι} {A B : CommAlg k} (f : A ⟶ B) (a) (v : ι → M')

open _root_.GRHReadable.New.Variety.HodgeTest _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.IsLocalization _root_.CategoryTheory.Functor.IsLocalization
variable {N N' : AbFunctor (CommAlg k)} {q : ℕ} (t : k) {C : Type _} [Category C]
  {P Q : HodgeTest k}

/-- For a functor Φ to k-algebras with underlying functor F to abelian groups, the pairing F ⊗ F
→ F given by multiplication. -/
def _root_.GRHReadable.CategoryTheory.Functor.mulPairing (Φ : C ⥤ AlgCat k) :
    let F := moduleCoeff (Φ ⋙ forget₂ (AlgCat k) (ModuleCat k))
    abTensor F F ⟶ F :=
  { app c := AddCommGrpCat.ofHom (LinearMap.mul' ℤ (ULift (Φ c))).toAddMonoidHom
    naturality _ _ f :=
      addCommGrp_tensor_hom_ext fun _ _ ↦ congrArg ULift.up (map_mul (Φ.map f).1 ..).symm }

/-! ### Hodge cohomology, scaling, localisation and base change -/

variable {E : Type} [CommRing E] [Algebra E k] {N N' : AbFunctor (CommAlg E)}

@[simp]
lemma HodgeH.baseChange_map (α : N' ⟶ N) (x : HodgeH N q) :
    baseChange (k := k) (map α x) = map (whiskerLeft (restrictAlg E k) α) x.baseChange :=
  -- Both paths restrict `α` along `sqZeroExt` and the restriction of scalars; the square of
  -- whiskerings that `map_pull_eq_pull_map` needs commutes, its other sides being identities.
  (map_pull_eq_pull_map (by aesop) q x).symm

/-! ### The universal point of a chart -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.LerayHirsch
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Leray–Hirsch map as a map of δ-functors, and dévissage from representable functors

A family θ of classes θ_i in Ext^{d_i}(Φ G, F), for an exact functor Φ, defines the Leray–Hirsch map
w ↦ Σ Φ(w_i) · θ_i. The file shows that its bijectivity at S can be proved by dévissage in S.

* `New.Variety.lerayHirsch`, `New.Variety.IsLerayHirschBasis`: the map, from finitely supported
  families in Ext(S, G) to Ext(Φ S, F), and its bijectivity.
* `New.Variety.isLerayHirschBasis_iff_allBijective_truncMap`: it is bijective iff its truncations to
  total degree below n all are.
* `New.Variety.Devissage.allBijective_of_allBijective_sigma_reprBy`: from disjoint unions of
  representable functors to all functors.
* `New.Variety.isLerayHirschBasis_of_reprBy`: from representable functors to all functors, for
  finitely many classes and Φ the restriction along a functor.

Notions from other files:
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups;
  `TotalH N F` is their direct sum over n, `x.toTotalH` is x placed in its degree, and
  `mapThenComp Φ t x` is the Yoneda product t ∘ Φ(x).
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.Devissage`: The five and four lemmas for a family of maps f_{N,n} : A N n → B N n,
  indexed by functors N : D → Ab and degrees n, as for a map of contravariant δ-functors.

## Relation to the literature

Known result: Leray–Hirsch theorem that a local basis of cohomology classes is a global basis. The
theorem is stated abstractly for Ext groups of functors and finitely many classes. It says that if
the Leray–Hirsch map is bijective on ℤ[h_c] for every representable functor h_c, then it is
bijective on every functor. Source: Leray, Hirsch; Hatcher, Algebraic Topology, Thm 4D.1; SGA 5 VII
(projective bundle formula).
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.DirectSum _root_.GRHReadable.New.Variety.TotalH _root_.Finsupp _root_.GRHReadable.New.Variety.H

variable {A C : Type 1} [Category A] [Category C]
  {Φ : (A ⥤ Ab) ⥤ AbFunctor C} [@IsExactFunctor A C _ _ Φ] {G : A ⥤ Ab} {S S' : AbFunctor A}
  {n e : ℕ} {F N M : AbFunctor C} {I : Type _} [DecidableEq I] {d : I → ℕ}
  (θ : ∀ i : I, H (Φ G) F (d i)) {X : ShortComplex (AbFunctor A)} (h : X.ShortExact)

/-! ### The map and its naturality -/

/-! ### Truncation by total degree -/

open scoped _root_.Classical in
/-- The truncation of finitely supported families (w_i) in total Ext(S, G) to total degree below
n: in w_i, keep the components of degree e with e + d_i < n. It is a ℤ-linear endomorphism of the
families `I →₀ TotalH S G`. -/
@[aesop simp]
def degreeTrunc (d : I → ℕ) (n : ℕ) :=
  (finsuppLequivDFinsupp (M := TotalH S G) ℤ).symm.conj
    (DFinsupp.mapRange.linearMap fun i ↦ lmap fun m ↦ if m + d i < n then .id else 0)

/-! ### Long exact sequences of truncated families -/

/-! ### Dévissage from representable functors -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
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

/-!
## The test category and coefficient functors

The test category and the coefficient functors of the p-adic comparison theorems. Cohomology
`New.Variety.H` N F n is an Ext group of functors C → Ab, and `New.Variety.moduleCoeff` makes a
functor to modules into coefficients.
-/

section PadicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AdicCompletion _root_.GRHReadable.New.Period _root_.WittVector _root_.ModuleCat _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S] (p : ℕ) [ThePrime p]
  (T M : Type) [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M]
  [IsScalarTower S T M] (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

/-! ### Tensor products of coefficients -/

/-- For a module M over the S-algebra T, the functor X ↦ M ⊗_S X from S-modules to T-modules. -/
def tensorWith : ModuleCat.{0} S ⥤ ModuleCat T where
  obj X := ModuleCat.of T (M ⊗[S] X)
  map f := ModuleCat.ofHom (AlgebraTensorModule.lTensor T M f.hom)

variable {M} in
/-- For m in M and a functor Φ to S-modules, the natural map of abelian-group-valued coefficient
functors Φ → M ⊗_S Φ sending x to m ⊗ x. -/
def tensorWith.mk : moduleCoeff Φ ⟶ moduleCoeff (Φ ⋙ tensorWith T M) :=
  whiskerRight {app A := AddCommGrpCat.ofHom (TensorProduct.mk S M (Φ A) m).toAddMonoidHom}
    AddCommGrpCat.uliftFunctor

variable {M} in
/-- The map `x ↦ m ⊗ x` is additive in `m`. -/
lemma tensorWith.mk_add (a b : M) :
    tensorWith.mk T (a + b) Φ = tensorWith.mk T a Φ + tensorWith.mk T b Φ := by
  ext
  exact ULift.down_injective (add_tmul ..)

variable {M} in
/-- Scalars from `S` pass through the tensor sign, where `End.asHom (CoeffAction.act s)` is
multiplication by `s` on the coefficient functor `moduleCoeff Φ`: `(s • m) ⊗ x = m ⊗ (s • x)`. -/
lemma tensorWith.mk_smul (s : S) :
    tensorWith.mk T (s • m) Φ = End.asHom (CoeffAction.act s) ≫ tensorWith.mk T m Φ := by
  ext
  exact ULift.down_injective (smul_tmul ..)

/-- The canonical T-linear map M ⊗_S H^n(N, Φ) → H^n(N, M ⊗_S Φ), sending m ⊗ z to the image of
z under x ↦ m ⊗ x. -/
def baseChangeMap (n : ℕ) :
    M ⊗[S] H N (moduleCoeff Φ) n →ₗ[T] H N (moduleCoeff (Φ ⋙ tensorWith T M)) n where
  toAddHom := AddMonoidHom.toAddHom <|
    liftAddHom
      ((pushHom N (moduleCoeff Φ) (moduleCoeff (Φ ⋙ tensorWith T M)) n).comp
        (AddMonoidHom.mk' (tensorWith.mk T · Φ) (tensorWith.mk_add T Φ)))
      fun (s : S) m x ↦ by
        change push N (tensorWith.mk T (s • m) Φ) n x = _
        rw [tensorWith.mk_smul, push_comp]
        rfl
  map_smul' t x := by
    induction x with
    | add x y hx hy => simp_all
    | tmul m x =>
      -- By `push_comp`, as `tensorWith.mk T (t • m) Φ` is `tensorWith.mk T m Φ` followed by `t`.
      exact .symm (push_comp ..).symm

variable {Φ}

variable (S) [Algebra Ainf T]

/-! ### Cells and p-adic tests -/

/-- A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a ring map from O_C to
their product. -/
structure PadicTest {p : ℕ} [ThePrime p] where
  /-- The index set of the product. -/
  Index : Type
  /-- The factors of the product, as types. -/
  Cell : Index → Type
  /-- There is at least one factor. -/
  [nonempty : Nonempty Index]
  /-- The ring structure of each factor. -/
  [commRing (i : Index) : CommRing (Cell i)]
  /-- Each factor is a cell. -/
  [isCell (i : Index) : IsCell p (Cell i)]
  /-- The structure map from O_C to the product of the factors. -/
  structureMap : OC →+* ∀ i : Index, Cell i

namespace PadicTest

attribute [instance] nonempty commRing isCell

end PadicTest

open _root_.GRHReadable.New.Variety.PadicTest _root_.Int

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
-- module Solutions.GRHReadable.Lib.General.Algebra.CohomologyBaseChange
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flat base change in functor cohomology, and the base change adjunction for algebras

Cohomology here is H^n(N, Φ) = Ext^n(N, Φ) in the category of functors from C to abelian groups,
where Φ is a functor to S-modules. For a module M over an S-algebra T, the base change map
`New.Variety.baseChangeMap` goes from M ⊗_S H^n(N, Φ) to H^n(N, M ⊗_S Φ).
`New.Variety.HasFlatBaseChange N` says that this map is bijective for all S, T, Φ, n and all M flat
over S. The file proves bijectivity for N = ℤ[h_A], with h_A the functor represented by A, by the
Yoneda lemma, shows that for flat M the maps admit dévissage in N, and transfers bijectivity along
bijective comparisons. It also shows that base change of algebras is left adjoint to restriction of
scalars, and that ring maps send powers of p to powers of p.

## Main definitions and results

* `New.Variety.HasBaseChange.baseChangeMap_bijective_freeAb_reprBy`: the base change map is
  bijective for N = ℤ[h_A], by the Yoneda lemma.
* `New.Variety.HasBaseChange.devissage`: for M flat it admits dévissage, being compatible with the
  long exact sequences of short exact sequences.
* `New.Variety.Comparison.IsBijective.baseChangeMap_bijective_iff`: along a bijective comparison
  from an N with flat base change, base change by a flat M on the target holds exactly when the
  comparison stays bijective after tensoring the coefficients with M.
* `New.Variety.algBaseChangeAdj`: for a k-algebra S, the functor A ↦ S ⊗_k A
  (`New.Variety.algBaseChange`) is left adjoint to restriction of scalars
  (`New.Variety.restrictAlg`).
* `New.Variety.pointMap_algBaseChange_unit_bijective`: the base change S ⊗_k B represents Hom(B, -)
  on S-algebras.

Notions from other files:
* `New.Variety.moduleCoeff`: A functor F from C to k-modules, regarded as a functor to abelian
  groups, so that it can serve as the coefficients of cohomology.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.tensorWith`: For a module M over the S-algebra T, the functor X ↦ M ⊗_S X from
  S-modules to T-modules.

## Relation to the literature

The arguments are the usual ones: the Yoneda lemma, exactness of tensoring with a flat module, and
the tensor-hom adjunction.
-/

namespace New.Variety

/-! ## Flat base change in functor cohomology: representable case and dévissage -/

section TensorCohomology

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Function _root_.Module _root_.Module.Flat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor

variable {C C' : Type 1} [Category C] [Category C']
  {S T M : Type} [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M]
  [Module T M] [IsScalarTower S T M]
  {Φ : C ⥤ ModuleCat S} {Φ' : C' ⥤ ModuleCat S} {φ : C' ⥤ C} {N K : AbFunctor C} {N' : AbFunctor C'}
  {n : ℕ} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)

/-- The base change map sends m ⊗ x to the image of the class x under the map of coefficients
y ↦ m ⊗ y. -/
@[simp]
lemma baseChangeMap_tmul (m : M) (x : H N (moduleCoeff Φ) n) :
    baseChangeMap T M N Φ n (m ⊗ₜ x) = push N (tensorWith.mk T m Φ) n x :=
  (rfl)

end TensorCohomology

/-! ## Base change of algebras as left adjoint to restriction of scalars -/

end New.Variety

/-!
## Ring maps and powers of p

A ring map `f : A → B` sends powers of p to powers of p; this is the condition under which it
induces a map of localisations `A[1/p] → B[1/p]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.ExtCocycles
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Ext¹ classes of cocycles of functors, and contraction on exterior algebras

For functors `N`, `F` from `C` to abelian groups (`New.Variety.AbFunctor C`),
`New.Variety.TotalH N F = ⨁ₙ Extⁿ(N, F)` is the total Ext group. Its Yoneda product is
`New.Variety.TotalH.comp x y`, with `x` first. A morphism `f` gives the class
`New.Variety.TotalH.homClass f` of degree 0, and `New.Variety.TotalH.map Φ` applies an exact functor
`Φ` degree by degree. The file proves a sign rule for connecting classes and attaches to a 1-cocycle
a class in `Ext¹`. For a semilinear map `φ = (φ₀, φ₁) : M → T' × M'`, it also defines
`New.Variety.contraction φ : ⋀ M → ⋀ M'`, which contracts with `φ₀` and applies `φ₁` to the
remaining factors, and proves a product rule for it.

## Main definitions and results

* `New.Variety.TotalH.extClass_sign_comm`: the connecting classes of a short exact sequence of
  functors `Ψ → Ξ → Φ` commute with a class of degree `a` up to the sign `(-1) ^ a`.
* `New.Variety.Cocycle`, `New.Variety.Cocycle.cohomClass`: a 1-cocycle from `F` to `G` twists
  `G × F` into an extension of `F` by `G`, hence a class in `Ext¹(F, G)`.
* `New.Variety.contraction_mul`: `New.Variety.contraction φ` is a graded derivation along
  `New.Variety.exteriorMapSnd φ`, the ring map of `φ₁`.

Notions from other files:
* `New.Variety.abTensor`: The pointwise tensor product over ℤ of two such functors, as a bifunctor.
* `New.Variety.restrictAlong`: For φ: C' → C, the functor N ↦ N∘φ from functors on C to functors on
  C', with values in D.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

/-!
## Ext¹ classes of 1-cocycles and signs of connecting classes

* `New.Variety.abTensor_shortExact`: tensoring with a short exact sequence of functors whose
  quotient is flat gives a short exact sequence.
* `New.Variety.Gm`: the unit group of a commutative ring, as a functor to abelian groups.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.AddCommGrpCat _root_.CategoryTheory.ShortComplex _root_.LinearMap _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.Limits.pushout

variable {C : Type 1} [Category C] {F G F' G' : AbFunctor C}

set_option backward.isDefEq.respectTransparency false

/-! ### The sign rule for connecting classes -/

/-! ### Cocycles and their extension classes -/

/-- A 1-cocycle from F to G: homomorphisms D(f): F(c) → G(d) for f: c → d, with
D(gf) = G(g)D(f) + D(g)F(f). -/
structure Cocycle (F G : AbFunctor C) where
  /-- The homomorphism `F(c) → G(d)` attached to a morphism `c ⟶ d`. -/
  component {c d : C} : (c ⟶ d) → (F.obj c ⟶ G.obj d)
  /-- The cocycle rule `D(gf) = G(g) D(f) + D(g) F(f)`. -/
  cocycle_comp {c d e : C} (f : c ⟶ d) (g : d ⟶ e) :
      component (f ≫ g) = component f ≫ G.map g + F.map f ≫ component g

namespace Cocycle

variable (D : Cocycle F G)

/-- For a cocycle D, the sequence G → E → F with E(c) = G(c) × F(c), where f acts by (y,x) ↦
(G(f)y + D(f)x, F(f)x). -/
@[local simp]
def extension : ShortComplex (AbFunctor C) where
  X₁ := G
  X₂ :=
    { obj c := AddCommGrpCat.of (G.obj c × F.obj c)
      map f :=
        ofHom (((G.map f).hom.coprod (D.component f).hom).prod
          ((F.map f).hom.comp (AddMonoidHom.snd ..)))
      map_id c := by
        -- the cocycle rule at `𝟙 c ≫ 𝟙 c` reads `D(𝟙) = D(𝟙) + D(𝟙)`
        have h_zero : D.component (𝟙 c) = 0 := by simpa using D.cocycle_comp (𝟙 c) (𝟙 c)
        aesop
      map_comp := by aesop (add simp [cocycle_comp, add_assoc]) }
  X₃ := F
  f := { app _ := ofHom (AddMonoidHom.inl ..) }
  g := { app _ := ofHom (AddMonoidHom.snd ..) }

end Cocycle

end New.Variety

/-!
## Contraction of exterior algebras along a semilinear map

* `New.Variety.contraction_one`, `New.Variety.contraction_ι_mul`: the recursion that determines
  `New.Variety.contraction φ`.
-/

section Contraction

open _root_.ExteriorAlgebra _root_.CliffordAlgebra

namespace New.Variety

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (φ : M →ₛₗ[a] T' × M')

/-- Contraction with `φ₀` for a semilinear map `φ = (φ₀, φ₁) : M → T' × M'`. It is the map
`⋀ M → ⋀ (T' × M')` induced by `φ`, followed by contraction with the first projection and then the
map to `⋀ M'`. -/
noncomputable def contraction : ExteriorAlgebra T M →ₛₗ[a] ExteriorAlgebra T' M' where
  toFun :=
    ExteriorAlgebra.map (LinearMap.snd T' T' M') ∘
      CliffordAlgebra.contractLeft (LinearMap.fst T' T' M') ∘ exteriorMap φ
  map_add' := by simp
  map_smul' := by simp

@[simp]
lemma contraction_one : contraction φ 1 = 0 := by simp [contraction]

/-- For semilinear φ: M→T'×M', the map of exterior algebras ΛM→ΛM' induced by the second
component M→M' of φ. -/
noncomputable abbrev exteriorMapSnd : ExteriorAlgebra T M →+* ExteriorAlgebra T' M' :=
  exteriorMap (LinearMap.snd T' T' M' ∘ₛₗ φ)

/-- The recursion: contracting `m ∧ x` gives `φ₀ m` times the image of `x`, minus `φ₁ m ∧` the
contraction of `x`. -/
@[simp]
lemma contraction_ι_mul (m : M) (x : ExteriorAlgebra T M) :
    contraction φ (ExteriorAlgebra.ι T m * x) =
      (φ m).1 • exteriorMapSnd φ x - ExteriorAlgebra.ι T' (φ m).2 * contraction φ x := by
  have h_snd :
      ExteriorAlgebra.map (LinearMap.snd T' T' M') (exteriorMap φ x) = exteriorMapSnd φ x := by
    induction x using left_induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add x x' ih ih' => simp [ih, ih']
    | ι_mul x m ih => simp [ih]
  simp [contraction, contractLeft_ι_mul, h_snd]

end New.Variety

end Contraction
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ChernClass
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tate module, Kummer sequence and the first Chern class of O(1) on the projective line

Let `g` be a functor from `C` to tests over a ring `A`, and let `ℓ` be a prime. The Tate module `𝕋`
of `G_m` along `g` sits in the Kummer sequence. When `A` is local and absolutely integrally closed
and `ℓ` is invertible in `A`, a section `ε` of `𝕋` makes `𝕋` act on every coefficient `M`
(`New.Variety.TorsionCoeff`: killed by `ℓ`, with Zariski descent). On the projective line `ℙ¹`, the
cocycle of `O(1)` and the Kummer class give the first Chern class `η ∈ H²(ℙ¹, 𝕋)`, and the
projective line formula `H(ℙ¹ × S) = H(S) ⊕ η H(S)` is stated as a property of a coefficient.

## Main definitions and results

* `New.Variety.shortExact_kummerSeq`: the Kummer sequence 0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0 is exact.
* `New.Variety.tateGen`, `New.Variety.isCohomEquiv_tensorPoint_tateGen`: a section ε of 𝕋 such that
  S → S ⊗ 𝕋, x ↦ x ⊗ ε, is bijective on Ext(−, F) for S killed by ℓ and F with Zariski descent. Here
  A is local and absolutely integrally closed, and the prime ℓ is invertible in A
  (`New.Variety.InvertsPrime`).
* `New.Variety.TorsionCoeff.tateAction`: the class in Ext⁰(M ⊗ 𝕋, M) inverse to x ↦ x ⊗ ε; it
  commutes with all classes between coefficients (`New.Variety.TorsionCoeff.tateAction_comm`).
* `New.Variety.TorsionCoeff.mulClass`: the product y · ξ of a class y in M with a class ξ in 𝕋,
  natural in M.
* `New.Variety.etaClass`: the class `η ∈ H²(ℙ¹, 𝕋)`, the cocycle class times the Kummer class.
* `New.Variety.TorsionCoeff.etaAt`, `New.Variety.TorsionCoeff.HasLineFormula`: product with `η`;
  `H(ℙ¹ × S) = H(S) ⊕ η H(S)`.

Notions from other files:
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.TestOver`: The category of tests over A: the full subcategory of commutative
  A-algebras whose underlying rings are test rings.
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups.
* `New.Variety.Cocycle`: A 1-cocycle from F to G: homomorphisms D(f): F(c) → G(d) for f: c → d with
  D(gf) = G(g)D(f) + D(g)F(f). It defines an extension of F by G.

## Relation to the literature

Known; see `Lib.Cohomology.ProjectiveLine.ConstantLineFormula` and
`Lib.PadicComparison.Duality.GoodPairs` for sources.
-/

noncomputable section

open _root_.AddMonoidHom in
/-- For an additive map χ from ℚ and a nonzero natural number n, n times the map x ↦ χ(x / n) is
χ. -/
theorem AddMonoidHom.nsmul_comp_mulRight_inv_natCast {G : Type*} [AddCommGroup G] (χ : ℚ →+ G)
    (n : ℕ) [NeZero n] : n • χ.comp (AddMonoidHom.mulRight (n : ℚ)⁻¹) = χ := by
  ext
  simp [← map_nsmul, mul_left_comm]

end
end GRHReadable
end


