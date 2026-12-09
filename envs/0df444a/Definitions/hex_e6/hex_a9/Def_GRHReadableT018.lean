-- Prove2me | Definitions.hex_e6.hex_a9.Def_GRHReadableT018
-- name    : GRHReadableT018
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:24:46.043704+00:00
-- url     : https://prove2.me/theorems/e6a9e557-fe15-5cd6-bc46-3bc049749d2b
-- title:
--   Definitions bundle GRHReadableT018 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 126 declarations of that development: 30 definitions, 1 inductive type or structure, 9 instances and 86 theorems. The definitions and types are `GRHReadable.New.CocyclesSplit`, `GRHReadable.New.Parameters.E`, `GRHReadable.New.Parameters.K`, `GRHReadable.New.Parameters.Φ`, `GRHReadable.New.Parameters.ζ`, `GRHReadable.New.QuadField.sqrtNegDInt`, `GRHReadable.New.Variety.Comparison.homOfValue`, `GRHReadable.New.Variety.IsPerfectTorsionFree`, `GRHReadable.New.Variety.IsReductionMod`, `GRHReadable.New.Variety.IsTensorClass`, `GRHReadable.New.Variety.TensorClassFamily`, `GRHReadable.New.Variety.algBaseChangeAdj`, `GRHReadable.New.Variety.algCompletion`, `GRHReadable.New.Variety.algCompletion.of`, `GRHReadable.New.Variety.baseChangeTranspose`, `GRHReadable.New.Variety.elementsProj`, `GRHReadable.New.Variety.homReprEquiv`, `GRHReadable.New.Variety.onePointFunctor`, `GRHReadable.New.Variety.pFlat`, `GRHReadable.New.Variety.periodAlg`, `GRHReadable.New.Variety.projLine`, `GRHReadable.New.Variety.projLine.unimodularRow`, `GRHReadable.New.Variety.projLinePow`, `GRHReadable.New.Variety.projLineSetoid`, `GRHReadable.New.Variety.sectionMap`, `GRHReadable.New.Variety.tautologicalSection`, `GRHReadable.New.Variety.tensorPoint`, `GRHReadable.New.Variety.wittFunctor`, `GRHReadable.New.liftIntegralFn`, `GRHReadable.New.localLevel`, `GRHReadable.New.weightEmbedding`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Unitary.Defs`, `Lib.ClassField.HeckeCharacter.Basic`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.Cohomology.Etale.Basic`, `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Etale.DenseSubfunctors`, `Lib.Cohomology.Etale.RelativeChains`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.Cohomology.ProjectiveLine.ChernClass`, `Lib.Cohomology.TorsionTheories`, `Lib.GLn.SchurModule.Basic`, `Lib.GLn.SchurModule.SchurMatrix`, `Lib.GaloisRep.BaseChange.Defs`, `Lib.GaloisRep.Hilbert90.TameActions`, `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Algebra.CohomologyBaseChange`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Analysis.HolomorphicIntegrals`, `Lib.General.Groups.ProfiniteCharacters`, `Lib.General.LinearAlgebra.IntegralLattices`, `Lib.General.Measure.HaarNormalisation`, `Lib.General.NumberTheory.EmbeddingsAndDifferent`, `Lib.General.NumberTheory.ImaginaryQuadraticField`, `Lib.PadicComparison.Completion`, `Lib.PadicComparison.Descent.TestCategory`, `Lib.PadicComparison.HodgeTate.ExtCocycles`, `Lib.Shimura.ComplexTheta.DimensionFormula`, `New.Reduction.Data.FieldsAndPlaces`, `New.UpperBound.ElementaryDivisors.InvariantAverage`.
--
--   **Imports.** It imports the bundles `GRHReadableT005`, `GRHReadableT006`, `GRHReadableT007`, `GRHReadableT008`, `GRHReadableT009` and `GRHReadableT010` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT026`, `GRHReadableT027`, `GRHReadableT028`, `GRHReadableT029` and `GRHReadableT030`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_7f.hex_8c.Def_GRHReadableT005
import Definitions.hex_35.hex_dd.Def_GRHReadableT006
import Definitions.hex_50.hex_47.Def_GRHReadableT007
import Definitions.hex_8a.hex_89.Def_GRHReadableT008
import Definitions.hex_58.hex_ea.Def_GRHReadableT009
import Definitions.hex_e9.hex_bc.Def_GRHReadableT010

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGfForall𝔸f _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopology𝔸f _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_betaK _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.toAdele_half_add_half _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.New.volume_selfAdjointCodifferent_one _root_.GRHReadable.New.volume_Ô _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- For CM fields, the place below the conjugate of `u` is the conjugate of the place below `u`. -/
lemma below_star [Algebra K L] (u : FinPlace L) : (star u).below K = star (u.below K) := by
  ext x
  have h_star : RingOfIntegers.mapRingHom (algebraMap K L) (star x) =
      star (RingOfIntegers.mapRingHom (algebraMap K L) x) :=
    RingOfIntegers.ext (map_star_CM (algebraMap K L) x)
  simp [h_star]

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

attribute [local simp] _root_.GRHReadable.New.algebraMap_eq_finAdeleIncl
/-- For `L / K` Galois, a finite adele of `L` comes from one of `K` if and only if it is fixed by
the action of the Galois group on finite adeles. -/
lemma mem_range_finAdeleIncl_iff [IsGalois K L] {y : 𝔸f L} :
    y ∈ (finAdeleIncl K L).range ↔ ∀ σ : Gal(L/K), adeleMap σ y = y := by
  have h_fix (σ : Gal(L/K)) : (σ : L →+* L).comp (algebraMap K L) = algebraMap K L :=
    RingHom.ext σ.commutes
  refine ⟨fun ⟨x, hx⟩ σ ↦ by rw [← hx, adeleMap_adeleMap, h_fix], fun hy ↦ ?_⟩
  -- Take `c` of trace one and write `y * c = ∑ a i • e i` in a basis `e`, with adelic `a i`.
  -- Summing over the Galois group gives `y = y * trace c = ∑ trace (e i) • a i`.
  obtain ⟨c, hc⟩ := trace_surjective K L 1
  let e : Basis (Fin (finrank K L)) K L := finBasis K L
  obtain ⟨a, ha⟩ := (isHomeomorph_adeleCombination e).surjective (y * c)
  refine ⟨∑ i, trace K L (e i) • a i, ?_⟩
  calc finAdeleIncl K L (∑ i, trace K L (e i) • a i)
    _ = ∑ i, finAdeleIncl K L (a i) * ∑ σ : Gal(L/K), (σ (e i) : 𝔸f L) := by
      simp [← map_sum (algebraMap L (𝔸f L)), ← trace_eq_sum_automorphisms, smul_def, mul_comm]
    _ = ∑ σ : Gal(L/K), adeleMap (σ : L →+* L) (adeleCombination e a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [Fintype.linearCombination, smul_def, h_fix]
    _ = ∑ σ : Gal(L/K), y * σ c := by simp [ha, hy]
    _ = y := by simp [← map_sum _, ← Finset.mul_sum, ← trace_eq_sum_automorphisms, hc]

end New

end AdeleBaseChange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- If the O-submodules M_i of R shrink to 0 along a filter, then the principal congruence
subgroups of level M_i eventually lie in any given neighbourhood of 1 in GL_n(R). -/
lemma eventually_congruenceGL_subset {ι : Type*} {l : Filter ι} {s : Set (GL n R)}
    {M : ι → Submodule O R} (h_small : Tendsto (fun i : ι ↦ (M i : Set R)) l (nhds 0).smallSets)
    (hs : s ∈ nhds (1 : GL n R)) :
    ∀ᶠ i : ι in l, ∀ g ∈ congruenceGL (M i) id, g ∈ s := by
  -- Follow `g` along the filter "`g ∈ congruenceGL (M i) id` for `i` far along `l`". The topology
  -- of `GL n R` is induced by `g ↦ (g, g⁻¹)`, so it suffices that both matrices tend to `1`.
  let F : Filter (GL n R) := l.bind fun i ↦ 𝓟 {g | g ∈ congruenceGL (M i) id}
  suffices h_le : F ≤ nhds 1 from h_le hs
  -- The entries of `g - 1` lie in `M i`, which shrinks to `0`.
  have h_val : Tendsto (fun g : GL n R ↦ g.val) F (nhds 1) := by
    refine tendsto_sub_nhds_zero_iff.1 (tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b U hU ↦ ?_)
    exact (h_small.eventually (mem_lift' hU)).mono fun i h_sub g ⟨_, h_entries⟩ ↦
      h_sub (h_entries a b)
  -- The congruence subgroups are closed under inversion.
  have h_inv : Tendsto (fun g : GL n R ↦ g⁻¹) F F := fun U hU ↦
    l.mem_of_superset hU fun i hi g hg ↦ hi ((congruenceGL (M i) id).inv_mem hg)
  rw [Units.isInducing_embedProduct.nhds_eq_comap, ← tendsto_iff_comap]
  exact h_val.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (h_val.comp h_inv))

end Components

/-! ### The local and adelic groups -/

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} {w : FinPlace E} (hw : w.IsSplit)

/-! ### Conjugate places and split places -/

variable (n) (S : Set (FinPlace E))

/-! ### Supports, levels and reductions -/

attribute [local simp] _root_.GRHReadable.New.evalAt_star_singleGL
/-- The elements of `New.Gf` whose component at each `w ∈ S` lies in the subgroup `K w`, with no
condition outside `S`; by default `K w` is `New.localIntGL`, the integral matrices with integral
inverse. -/
def localLevel (K : (w : FinPlace E) → Subgroup (GL n (LocField w)) := fun w ↦ localIntGL n w) :
    Subgroup (Gf E n) where
  carrier := {g : Gf E n | ∀ w ∈ S, g.atPlace w ∈ K w}
  mul_mem' := by simp_all [mul_mem]
  one_mem' := by simp
  inv_mem' := by simp_all

end SplitPlaces

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

/-- An element of the finite adelic unitary group G_f lies in `localLevel n S K` iff its component
at each place `w ∈ S` lies in the subgroup `K w` of GL_n(E_w). -/
lemma mem_localLevel {S : Set (FinPlace E)} {K : (w : FinPlace E) → Subgroup (GL n (LocField w))}
    {g : Gf E n} : g ∈ localLevel n S K ↔ ∀ w ∈ S, g.atPlace w ∈ K w :=
  .rfl

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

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
-- module Solutions.GRHReadable.Lib.General.Groups.ProfiniteCharacters
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-! ## Characters of a profinite group and its abelianisation -/

namespace New

open _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fact _root_.QuotientGroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.GRHReadable.New.QZ _root_.DFunLike

attribute [instance] isClosed_topologicalClosure

end New

/-! ## Extension of homomorphisms into a divisible group -/

section ExtendCharacter

open _root_.QuotientGroup

/-- Let `A` and `G` be commutative groups, `C` a divisible commutative group, `f : A → G` a
homomorphism and `H` a subgroup of `G`. A homomorphism `θ : A → C` that is trivial at every `a` with
`f a ∈ H` factors as `χ ∘ f` for some homomorphism `χ : G → C` trivial on `H`. -/
lemma New.exists_monoidHom_extend {A G C : Type*} [CommGroup A] [CommGroup G] [CommGroup C]
    [d : DivisibleBy (Additive C) ℤ] (f : A →* G) (θ : A →* C) (H : Subgroup G)
    (h_triv : ∀ a : A, f a ∈ H → θ a = 1) :
    ∃ χ : G →* C, H ≤ χ.ker ∧ ∀ a : A, χ (f a) = θ a := by
  -- Extend `θ` from `A` to the quotient `G ⧸ H`, then pull it back to `G`.
  have h_ker : ((mk' H).comp f).ker ≤ θ.ker := fun a ha ↦ h_triv a ((eq_one_iff (f a)).1 ha)
  obtain ⟨v, hv⟩ : ∃ v : Additive (G ⧸ H) →+ Additive C,
      ∀ a : A, v (.ofMul (f a : G ⧸ H)) = .ofMul (θ a) :=
    QZ.exists_extend ((mk' H).comp f).toAdditive θ.toAdditive h_ker
  refine ⟨v.toMultiplicative.comp (mk' H), fun g hg ↦ ?_, hv⟩
  change v (.ofMul (g : G ⧸ H)) = 0
  rw [(eq_one_iff g).2 hg, ofMul_one, map_zero]

end ExtendCharacter

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGfForall𝔸f _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopology𝔸f _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-! ### The prime induced by an embedding -/

/-! ### Extension to the completion and to finite adeles -/

/-- The norm valuation of `F` pulled back along `New.placeOfEmbExtension σ` is equivalent to the
valuation `Valued.v` of the completion at `New.placeOfEmb σ`. -/
lemma valuation_comap_placeOfEmbExtension_isEquiv :
    (valuation.comap (placeOfEmbExtension σ)).IsEquiv Valued.v :=
  let ⟨_, _, _, h_equiv⟩ := (exists_placeOfEmb_extension σ).choose_spec
  h_equiv

/-- Two finite adeles `x` and `y` have images of the same norm under the extension of `σ`
exactly when their components at the prime `New.placeOfEmb σ` have the same valuation. -/
lemma norm_adeleExtension_eq_iff {x : 𝔸f E} (y : 𝔸f E) :
    ‖adeleExtension σ x‖ = ‖adeleExtension σ y‖ ↔ v (x (placeOfEmb σ)) = v (y (placeOfEmb σ)) :=
  -- Equal norms are equal values of the valuation `‖placeOfEmbExtension σ ·‖₊`.
  coe_inj.trans (valuation_comap_placeOfEmbExtension_isEquiv σ).eq_iff

variable [IsCMField E]

/-! ### Compatibility with complex conjugation -/

omit [CharZero F] in
/-- For a CM field `E`, the prime induced by `σ` composed with complex conjugation is the complex
conjugate of the prime induced by `σ`. -/
lemma placeOfEmb_comp_star : placeOfEmb (σ.comp conj) = star (placeOfEmb σ) := by
  -- An integer `x` lies in either prime exactly when `‖σ (star x)‖ < 1`.
  ext x
  rw [mem_placeOfEmb, mem_star_place, mem_placeOfEmb, coe_star_ringOfIntegers]
  rfl

/-- For a CM field `E`, applying the extension of `σ` to the complex conjugate of a finite adele
gives the extension of `σ` composed with complex conjugation. -/
lemma adeleExtension_star :
    ∀ x : 𝔸f E, adeleExtension σ (star x) = adeleExtension (σ.comp conj) x :=
  -- Both sides are continuous and agree on `E`, which is dense in the finite adeles.
  denseRange_algebraMap_finAdele.eq fun a ↦ by
    rw [star_algebraMap_finAdele, adeleExtension_algebraMap, adeleExtension_algebraMap]
    rfl

/-- The embedding `x ↦ ι (Φ v (conj x))` of `E` into `F`, for `ι : ℂ →+* F` and an infinite
place `v` with chosen complex embedding `Φ v`. -/
abbrev weightEmbedding {E : Type*} [Field E] [CMType E]
    (ι : ℂ →+* F) (v : InfinitePlace E) : E →+* F :=
  (ι.comp (Φ v)).comp (starRingEnd E)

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
-- module Solutions.GRHReadable.Lib.General.NumberTheory.EmbeddingsAndDifferent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The norm from a CM field `E` to its maximal real subfield is `x * x̄`. -/
lemma norm_maximalRealSubfield_eq_mul_star (x : E) :
    (Algebra.norm (maximalRealSubfield E) x : E) = x * star x := by
  classical
  refine (norm_eq_prod_automorphisms (maximalRealSubfield E) x).trans ?_
  rw [← pair_complexConj_eq_univ, prod_pair (complexConj_ne_one E).symm, AlgEquiv.one_apply,
    complexConj_apply_eq_star]

end New

end RealSubfield

/-! ## Complex embeddings of a totally complex field in conjugate pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-! ## Smith normal form over valuation pairs -/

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

namespace New

/-!
## Integral matrices, congruence subgroups of U(J), unimodular forms

`New.unitaryLevel R u J` is the group of integral isometries of `J` congruent to `1` modulo `u`. A
shape `𝔰` gives a number `ϱ` of hyperbolic planes and the index set of a middle space. For a Gram
matrix `T : 𝔰.Form A` of the middle space, `T.splitGram` is the Gram matrix of its orthogonal sum
with the `ϱ` planes.

* `New.IsUnimodular.mem_unitaryLevel`: let `J` be unimodular, let `R` be stable under the
  involution, and let `u` lie in `R`. Then the congruence alone gives membership in the level.
-/

/-!
## Functions of integral matrices and column lattices

* `New.liftIntegralFn`: a function of matrices over `B`, pulled back along `π : R → B` to integral
  matrices over `A` and extended by zero.
* `New.liftIntegralFn_mul`: multiplying the argument on both sides by invertible matrices over `R`
  corresponds to multiplying the argument of the function by their images under `π`.
-/

section ColumnLattices

open _root_.GRHReadable.Matrix _root_.Matrix

variable {A : Type*} [CommRing A] {R : Subring A} {m n : Type*} [Fintype n] {M : Matrix m n A}

open scoped _root_.Classical in
/-- For π : R → B, the ℂ-linear map sending a function f on matrices over B to the function on
matrices S over A that is f(πS) for S integral, else 0. -/
noncomputable def liftIntegralFn {B : Type*} (π : R → B) [Fintype m] :
    (Matrix m n B → ℂ) →ₗ[ℂ] Matrix m n A → ℂ :=
  IsLinearMap.mk'
    (fun (f : Matrix m n B → ℂ) (S : Matrix m n A) ↦
      if h : ∀ (i : m) (j : n), S i j ∈ R then f (of fun i j ↦ π ⟨S i j, h i j⟩) else 0)
    ⟨by aesop, by aesop⟩

end ColumnLattices

end New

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
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.U end GRHReadable.New.U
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

/-!
## Matching pairs and split cocycles

This section states when test functions on a set `A` (a unitary group over the base, mapped by `j`)
and on the unitary group over `R` match in base change. Here `σ` is a ring endomorphism of `R` that
commutes with `star`. `New.U.mapEnd h` is the action of `σ` on the unitary group, `New.twistedNorm`
is the twisted norm of length `q`, and `u : R` selects the places concerned. "The support of `u`"
means where `u` is `1`, as for an idempotent, though nothing here assumes `u * u = u`. The
conditions multiply by `u` or by `1 - u`.
-/

section MatchingPairDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.U _root_.Function

variable {R n A : Type*} [CommRing R] [Fintype n] [DecidableEq n] {σ : R →+* R} [StarRing R]
  (h : ∀ (x : R), σ (star x) = star (σ x)) (q : ℕ) (u : R) (D : Subgroup Rˣ)
  (γ : U (1 : Matrix n n R)) (P z : Polynomial R) (j : A → U (1 : Matrix n n R))
  (K : Subgroup (U (1 : Matrix n n R)))

/-- The cocycles in `K` split on the support of `u`: every `s ∈ K` whose twisted norm of length `q`
under `τ` is `1` has some `t ∈ K` with `(1 - u) • t = (1 - u) • 1` (`t` is `1` off the support of
`u`) and `u • (t⁻¹ * s * τ t) = u • 1` (on the support of `u`, `s = t * (τ t)⁻¹`). Here `.val.val`
is the matrix of an element of the unitary group. -/
def CocyclesSplit (τ : U (1 : Matrix n n R) → U (1 : Matrix n n R)) : Prop :=
  ∀ s ∈ K, twistedNorm τ q s = 1 → ∃ t ∈ K,
    (1 - u) • t.val.val = (1 - u) • 1 ∧ u • (t⁻¹ * s * τ t).val.val = u • 1

end MatchingPairDefs

/-! ## Base change and Galois action on finite adelic points -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Hilbert90.TameActions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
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

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.MulEquiv _root_.Algebra _root_.Ideal.Algebra

namespace New

variable {R n B V : Type*} [CommRing R] [CommRing B] [Fintype n] [DecidableEq n]
  {σ : R →+* R} {p : ℕ} {m x : R} {θ : B →+* B} [AddCommGroup V] [Module R V]

/-! ### The five conditions of a tame action -/

/-! ### Norms, traces and examples of tame actions -/

/-- For a ring endomorphism `σ` of `R`, an element `m` and `p : ℕ`, the `p`-th iterate of
`y ↦ m * σ y` sends `x` to the norm `∏ i < p, (σ ^ i) m` times `(σ ^ p) x`. -/
lemma iterate_mul_apply :
    ∀ x : R, (fun y : R ↦ m * σ y)^[p] x = (∏ i ∈ range p, (σ ^ i) m) * (σ ^ p) x := by
  -- one more step multiplies by `m` and shifts every factor of the norm by `σ`
  induction p with
  | zero => simp
  | succ p ih =>
    intro x
    rw [iterate_succ_apply', ih, map_mul, map_prod, prod_range_succ', pow_zero, RingHom.coe_one,
      id_eq]
    simp only [RingHom.coe_pow, iterate_succ_apply']
    ring

/-! ### Profinite rings -/

/-! ### Passing to finite quotients and descent at a prime -/

/-! ### Hilbert 90 and norms at level `m` -/

end New

end TameDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Hilbert90.UnitaryGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.volume_selfAdjointCodifferent_one _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hilbert 90 for unitary groups over profinite rings and for finite ideles

This file proves Hilbert 90 for the unitary group over a profinite ring, with a congruence modulo
`m`. On the way it constructs fixed units in `O[X]/Q`
(`New.exists_fixed_isUnit_pow_mul_one_add_mul_eq_pow`) and orthonormal frames fixed by `τ` for
invertible hermitian matrices (`New.exists_fixed_orthonormal_frame`). It also proves Hilbert 90 for
the finite ideles of `L`, for an automorphism `σ` of `L/K` acting through `New.adeleMap`. This
follows from Galois descent for the semilinear map `x ↦ u * σ x`, together with the fact that two of
its fixed points have a common divisor that is again fixed.

The main results `New.exists_fixed_orthonormal_frame` and `New.unitary_hilbert90_at_level` share
these hypotheses: `New.IsProfiniteRing O` (`O` is profinite); `New.IsTameAtLevel τ p 0`, which says
that `τ ^ p = 1`, `0 < p` and some element has trace `1`; `τ` commutes with `star` and fixes `c`,
and `c - star c` is a unit.

The lemmas before them concern the polynomial `X * (-w) ^ k`, for an inverse `w` of `1 + m X` modulo
`Q`, and endomorphisms of `O[X]/Q`; they state their own hypotheses.

## Main definitions and results

* `New.unitary_hilbert90_at_level`: Hilbert 90 for the unitary group, with a congruence modulo `m`.
* `New.hilbert90_finite_idele`: Hilbert 90 for the finite ideles, for an automorphism of `L/K`.

Notions from other files:
* `New.IsTameAtLevel σ p m`: `σ ^ p = 1` with `0 < p`, `σ m = m`, some element has trace `1` modulo
  `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not containing `m`.
* `New.IsProfiniteRing R`: every sequence has a unique limit modulo each natural number `M ≠ 0`,
  along the hyperfilter.

## Relation to the literature

Known; see `Lib.GaloisRep.Hilbert90.TameActions` for sources.
-/

/-!
## Hilbert 90 for unitary groups over profinite rings
-/

/-!
## Hilbert 90 for finite ideles

`New.hilbert90_finite_idele` is Hilbert's Theorem 90 for the finite adeles of `L` and an
automorphism `σ` of `L/K`, acting through `New.adeleMap`. It follows from Galois descent for the
semilinear map `x ↦ u * σ x`, together with the fact that two of its fixed points have a common
divisor that is again fixed.
-/

section IdeleHilbert90

open _root_.AlgEquiv _root_.Valued

namespace New

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] {σ : Gal(L/K)} {u : 𝔸f L}

/-- The `i`-th iterate of the action of `σ` on finite adeles is the action of `σ ^ i`. -/
lemma adeleMap_gal_pow (i : ℕ) :
    adeleMap (σ : L →+* L) ^ i = adeleMap (↑(σ ^ i) : L →+* L) := by
  induction i with
  | zero =>
    ext1 x
    simp [aut_one]
  | succ i ih =>
    ext1 x
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, ih, adeleMap_adeleMap, pow_succ]
    rfl

/-- Let `a` and `b` be finite adeles of `L` that solve `u * σ x = x`, where `σ` acts through
`New.adeleMap`. Then some solution `c` divides both: at each place take whichever of `a`, `b` has
the larger valuation. -/
lemma exists_dvd_dvd_mul_adeleMap_eq {a b : 𝔸f L} (ha : u * adeleMap (σ : L →+* L) a = a)
    (hb : u * adeleMap (σ : L →+* L) b = b) :
    ∃ c : 𝔸f L, c ∣ a ∧ c ∣ b ∧ u * adeleMap (σ : L →+* L) c = c := by
  let c : 𝔸f L := b + idem {w | v (b w) ≤ v (a w)} * (a - b)
  have c_apply (w : FinPlace L) : c w = if v (b w) ≤ v (a w) then a w else b w := by
    by_cases h : v (b w) ≤ v (a w) <;> simp [c, h]
  have dvd_of_le {x : 𝔸f L} (hx : ∀ w : FinPlace L, v (x w) ≤ v (c w)) : c ∣ x := by
    obtain ⟨y, -, hy⟩ := exists_eq_mul_iff_v_le.mpr hx
    exact ⟨y, hy⟩
  have ha_le (w : FinPlace L) : v (a w) ≤ v (c w) := by grind
  have hb_le (w : FinPlace L) : v (b w) ≤ v (c w) := by simp [c_apply, apply_ite]
  refine ⟨c, dvd_of_le ha_le, dvd_of_le hb_le, DFunLike.ext _ _ fun w ↦ ?_⟩
  have haw : u w * adeleMap (σ : L →+* L) a w = a w := by rw [← finAdele_mul_apply, ha]
  have hbw : u w * adeleMap (σ : L →+* L) b w = b w := by rw [← finAdele_mul_apply, hb]
  change u w * adeleMap (σ : L →+* L) c w = c w
  by_cases hw : u w = 0
  · -- both `a` and `b`, hence `c`, vanish at a zero of `u`
    have ha_zero : a w = 0 := by rw [← haw, hw, zero_mul]
    simp [c_apply, hw, ha_zero, show b w = 0 by rw [← hbw, hw, zero_mul]]
  · rw [adeleMap_apply (σ : L →+* L) rfl] at haw hbw ⊢
    -- Since `σ` preserves valuations, the choice at `w` agrees with that at the pullback of `w`.
    have h_choice : v (b w) ≤ v (a w) ↔
        v (b (FinPlace.comap (σ : L →+* L) w)) ≤ v (a (FinPlace.comap (σ : L →+* L) w)) := by
      rw [← haw, ← hbw]
      simp [zero_lt_iff, hw, v_locMap_eq_of_surjective (σ : L →+* L) rfl σ.surjective]
    rw [c_apply, c_apply, if_congr h_choice rfl rfl]
    split_ifs
    exacts [haw, hbw]

end New

end IdeleHilbert90
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

variable {E}
  {R : Type*} [CommMonoid R] [StarMul R] [TopologicalSpace R] [ContinuousMul R] [ContinuousStar R]

lemma coe_divStar (x : Rˣ) : (divStar x).val = x * star ↑x⁻¹ := rfl

/-- On a unitary adele `w`, where `w / w̄ = w * w`, the base change of `ν` is `ν (w * w)`. -/
lemma AutChar.baseChange_toUnits (ν : AutChar E) (w : unitary (𝔸 E)) :
    ν.baseChange.val (Unitary.toUnits w) = ν.val (w * w) := by
  have h_div : divStar (Unitary.toUnits w) = w * w :=
    Subtype.ext (congrArg (w.val * ·) (star_star w.val))
  exact congrArg ν.val h_div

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

section CharacterLevels

open _root_.NumberField _root_.NumberField.IsCMField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup

namespace New

variable {E : Type*} [Field E] [CMType E]
  (S : Finset (FinPlace E)) (u : unitary (𝔸 E))

open _root_.Prod

variable {E : Type*} [Field E] [NumberField E] in
lemma reduceAt_eq_one_iff {w : FinPlace E} {x : Ô E} :
    reduceAt w x = 1 ↔ Valued.v (x.val w - 1) < 1 := by
  rw [← sub_eq_zero, ← map_one (reduceAt w), ← map_sub, reduceAt_eq_zero]
  simp

/-- If an idele `y` satisfies `y = u * ȳ` for some `u` in `U(1)(𝔸)`, then `y / ȳ = u`. -/
lemma divStar_eq_of_eq_mul_star {y : (𝔸 E)ˣ} {u : unitary (𝔸 E)}
    (h_eq : (y : 𝔸 E) = (u : 𝔸 E) * star (y : 𝔸 E)) :
    divStar y = u := by
  apply Subtype.ext
  rw [coe_divStar]
  nth_rw 1 [h_eq]
  rw [mul_assoc, ← star_mul', Units.mul_inv, star_one, mul_one]

/-- Hilbert's Theorem 90 for a field with an involution that negates some nonzero element `j`: an
element `a` with `a * star a = 1` satisfies `b = a * star b`, that is `a = b / star b`, for some
nonzero `b`. -/
theorem exists_eq_mul_star {K : Type*} [Field K] [StarRing K] {j : K} (hj_ne : j ≠ 0)
    (hj_star : star j = -j) {a : K} (ha_norm : a * star a = 1) :
    ∃ b : K, b ≠ 0 ∧ b = a * star b := by
  by_cases h_one_add : 1 + a = 0
  · exact ⟨j, hj_ne, by linear_combination (-a) * hj_star + j * h_one_add⟩
  · exact ⟨1 + a, h_one_add, by simp [mul_add, ha_norm, add_comm]⟩

end New

end CharacterLevels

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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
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

section TestRings

open _root_.IsLocalRing _root_.ValuationRing _root_.IsLocalization _root_.GRHReadable.New.Variety.IsAbsIntegrallyClosed _root_.LocallyConstant _root_.Ideal.Quotient

universe u

variable {A : Type u}
  {B : Type*} [CommRing A] [CommRing B]
  {M : Submonoid A} {f : A →+* B} (K : Type*) [Field K] [IsAlgClosed K]

/-- An absolutely integrally closed domain `A` in which of any two elements one divides the other
(`PreValuationRing A`) is a test ring: the idempotent `e` can be taken to be `1` or `0`. -/
lemma isTest_of_preValuationRing [IsDomain A] [PreValuationRing A] [IsAbsIntegrallyClosed A] :
    IsTest A where
  toIsAbsIntegrallyClosed := inferInstance
  isComparableRing := by
    -- take `e = 1` if `a ∣ b` and `e = 0` if `b ∣ a`
    intro a b
    obtain h_dvd | h_dvd := dvd_total a b
    · exact ⟨1, .one, by simpa using h_dvd, by simp⟩
    · exact ⟨0, .zero, by simp, by simpa using h_dvd⟩
  isReduced := inferInstance

/-! ### Products, localisations and quotients of test rings -/

/-- A product of test rings is a test ring. -/
lemma IsTest.pi {ι : Type*} {R : ι → Type*} [∀ i : ι, CommRing (R i)]
    (h_test : ∀ i : ι, IsTest (R i)) : IsTest (∀ i : ι, R i) := by
  have h_red (i : ι) : IsReduced (R i) := (h_test i).isReduced
  refine
    { exists_root := fun P hP h_deg ↦ ?_
      isComparableRing := fun a b ↦ ?_
      isReduced := inferInstance }
  · -- choose a root of `P` in every factor
    have h_root (i : ι) : ∃ x : R i, P.eval₂ (Pi.evalRingHom R i) x = 0 :=
      (h_test i).exists_eval₂_eq_zero (Pi.evalRingHom R i) hP h_deg
    choose x hx using h_root
    -- the `i`-th component of `P(x)` is `P` evaluated at `x i` through the projection to `R i`
    have h_eval (i : ι) : P.eval x i = P.eval₂ (Pi.evalRingHom R i) (x i) := by
      simp [P.eval₂_eq_sum_range, Polynomial.eval]
    exact ⟨x, funext fun i ↦ (h_eval i).trans (hx i)⟩
  · -- choose a comparing idempotent in every factor
    have h_idem (i : ι) :
        ∃ e : R i, IsIdempotentElem e ∧ a i ∣ e * b i ∧ b i ∣ (1 - e) * a i :=
      (h_test i).isComparableRing (a i) (b i)
    choose e he_idem h_dvd_ab h_dvd_ba using h_idem
    exact ⟨e, funext he_idem, pi_dvd_iff.mpr h_dvd_ab, pi_dvd_iff.mpr h_dvd_ba⟩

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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.Function _root_.GRHReadable.New.Variety.H _root_.CategoryTheory.ShortComplex _root_.CategoryTheory.ShortExact _root_.CategoryTheory.ShortComplex.ShortExact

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

variable {c c' a a' α' α}

/-- If `α' : K ⟶ M` induces bijections on cohomology with coefficients `F`, then `α' ≫ α` does if
and only if `α : M ⟶ N` does. -/
lemma IsCohomEquiv.comp_iff (h' : IsCohomEquiv F α') :
    IsCohomEquiv F (α' ≫ α) ↔ IsCohomEquiv F α := by
  refine forall_congr' fun n ↦ ?_
  rw [show ⇑(H.map F (α' ≫ α) n) = H.map F α' n ∘ H.map F α n from funext (H.map_comp α' α)]
  exact (h' n).of_comp_iff' _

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

/-- The additive Yoneda lemma: maps ℤ[h_A] → F correspond to elements of F(A), compatibly with
addition; here h_A = Hom(A, −) is the functor represented by `A` (`New.Variety.reprBy`). -/
def homReprEquiv (F : C ⥤ Ab) : (freeAb (reprBy A) ⟶ F) ≃+ F A :=
  -- The universal property of `freeAb`, then the Yoneda lemma.
  ⟨(freeAb.homEquiv (reprBy A) F).trans uliftCoyonedaEquiv, by tauto⟩

/-- The additive Yoneda bijection is natural in the target: composing with `e : E ⟶ F` corresponds
to applying `e` at `A`. -/
lemma homReprEquiv_comp {E : C ⥤ Ab} (f : freeAb (reprBy A) ⟶ E) (e : E ⟶ F) :
    homReprEquiv A F (f ≫ e) = e.app A (homReprEquiv A E f) :=
  rfl

/-- The free abelian group ℤ[h_A] on a represented functor is projective. -/
instance instProjectiveFunctorAbObjTypeFreeAbReprBy : Projective (freeAb (reprBy A)) where
  factors {E X} f e h_epi := by
    -- By `homReprEquiv` a lift of `f` along `e` is a preimage of `homReprEquiv A X f` under the
    -- value of `e` at `A`, which is surjective since `e` is an epimorphism.
    obtain ⟨x, hx⟩ :=
      (AddCommGrpCat.epi_iff_surjective (e.app A)).mp inferInstance (homReprEquiv A X f)
    refine ⟨(homReprEquiv A E).symm x, (homReprEquiv A X).injective ?_⟩
    rw [homReprEquiv_comp, AddEquiv.apply_symm_apply, hx]

/-! ### Cokernels and relative chains -/

end New.Variety

end Representable

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.LongExactSequences
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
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

/-!
## Four and five lemmas and the long exact Ext sequences
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.Function _root_.GRHReadable.New.Variety.LongExactSeq _root_.GRHReadable.New.Variety.H _root_.CategoryTheory.ShortComplex

variable {A B A' B' : ℕ → Type*} (f : ∀ n : ℕ, A n → B n) {r : ℕ}
  {C C' : Type 1} [Category C] [Category C']
  {F N : AbFunctor C} {F' : AbFunctor C'} {n : ℕ} {N' : AbFunctor C'} {L : LongExactSeq}
  {L' : LongExactSeq} {S : ShortComplex (AbFunctor C)} {S' : ShortComplex (AbFunctor C')}
  {a : (n : ℕ) → L.A n →+ L'.A n} {b : (n : ℕ) → L.B n →+ L'.B n} {c : (n : ℕ) → L.C n →+ L'.C n}

/-! ### Bijectivity up to a given place and bijective sides of a square -/

variable {f}

set_option backward.isDefEq.respectTransparency false

/-- In a long exact sequence, if all maps g : B m → C m with m < n are surjective, then
f : A n → B n is injective. -/
lemma LongExactSeq.f_injective_of_g_surjective (L : LongExactSeq)
    (hg : ∀ m : ℕ, m < n → Surjective (L.g m)) : Function.Injective (L.f n) := by
  cases n with
  | zero => exact L.injective_f
  | succ m =>
    -- the kernel of `f` is the image of `δ`, which vanishes as `g` is onto
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (L.exact_delta_f m x).1 hx
    exact (L.exact_g_delta m y).2 (hg m m.lt_succ_self y)

/-- For 0 → X₁ → X₂ → X₃ → 0 short exact, X₁ → X₂ induces bijections on Extⁿ(-, F) for all n (it is
a cohomological equivalence for F) exactly when Extⁿ(X₃, F) = 0 for all n. -/
lemma isCohomEquiv_iff_subsingleton (hS : S.ShortExact) :
    IsCohomEquiv F S.f ↔ ∀ n : ℕ, Subsingleton (H S.X₃ F n) := by
  -- The long exact sequence `contravariant hS F` is Hⁿ(X₃) → Hⁿ(X₂) → Hⁿ(X₁) → Hⁿ⁺¹(X₃), and its
  -- middle map is the pull-back along `S.f`.
  refine ⟨fun h n ↦ ?_, fun h n ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · -- The middle map is onto in all degrees, so Hⁿ(X₃) → Hⁿ(X₂) is injective; its image is killed
    -- by the injective middle map, so it is zero.
    have hf_inj : Function.Injective ((contravariant hS F).f n) :=
      (contravariant hS F).f_injective_of_g_surjective fun m _ ↦ (h m).surjective
    have h_comp (x : H S.X₃ F n) : H.map F S.f n ((contravariant hS F).f n x) = 0 :=
      ((contravariant hS F).exact_f_g n).apply_apply_eq_zero x
    exact ⟨fun x y ↦ hf_inj ((h n).injective ((h_comp x).trans (h_comp y).symm))⟩
  · -- injective: the kernel is the image of Hⁿ(X₃) = 0
    refine (injective_iff_map_eq_zero _).2 fun (x : H S.X₂ F n) (hx : H.map F S.f n x = 0) ↦ ?_
    obtain ⟨z, rfl⟩ := ((contravariant hS F).exact_f_g n x).1 hx
    exact (congrArg _ ((h n).elim z 0)).trans (map_zero _)
  · -- onto: the connecting map lands in Hⁿ⁺¹(X₃) = 0
    exact ((contravariant hS F).exact_g_delta n y).1 ((h (n + 1)).allEq _ _)

/-- For a short exact sequence 0 → X₁ → X₂ → X₃ → 0 of functors with Extⁿ(X₁,F) = 0 for all n,
the pull-back Extⁿ(X₃,F) → Extⁿ(X₂,F) is bijective for all n. -/
lemma isCohomEquiv_quotient_of_acyclic (hS : S.ShortExact)
    (hX₁ : ∀ (n : ℕ) (x : H S.X₁ F n), x = 0) : IsCohomEquiv F S.g := by
  -- the pull-back along `S.g` is the first map of `contravariant hS F`, whose third terms vanish
  intro n
  have hg_surj (m : ℕ) : Surjective ((contravariant hS F).g m) :=
    fun z ↦ ⟨0, (map_zero _).trans (hX₁ m z).symm⟩
  exact ⟨(contravariant hS F).f_injective_of_g_surjective fun m _ ↦ hg_surj m,
    fun y ↦ ((contravariant hS F).exact_f_g n y).1 (hX₁ n _)⟩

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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.BijectiveUpTo end GRHReadable.New.Variety.BijectiveUpTo
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.IsCohomEquiv end GRHReadable.New.Variety.IsCohomEquiv
namespace GRHReadable.New.Variety.IsPointwiseSurjective end GRHReadable.New.Variety.IsPointwiseSurjective
namespace GRHReadable.New.Variety.cech end GRHReadable.New.Variety.cech
namespace GRHReadable.New.Variety.fibreProd end GRHReadable.New.Variety.fibreProd
namespace GRHReadable.New.Variety.sigma end GRHReadable.New.Variety.sigma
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

/-! ## Bijective comparisons: representable case, fibres, universal points -/

section BijectiveComparisons

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.cech _root_.CategoryTheory.Arrow _root_.GRHReadable.New.Variety.BijectiveUpTo _root_.GRHReadable.New.Variety.sigma _root_.GRHReadable.New.Variety.IsPointwiseSurjective _root_.GRHReadable.New.Variety.fibreProd _root_.CategoryTheory.Iso

variable {C C' C'' : Type 1} [Category C] [Category C'] [Category C'']
  {F G N : AbFunctor C} {F' G' N' : AbFunctor C'} {F'' N'' : AbFunctor C''} {Y E : C ⥤ Type 1}
  {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} (c : Comparison F F') {A : C} {B : C'}
  (u : Y' ⟶ c.functor ⋙ reprBy A)

/-! ### Bijective comparisons and representable functors -/

/-- If `Y` is represented by `B` through the point `z`, then `freeAb.obj Y` is projective and
maps from it to `F` are determined bijectively by the image of `z` in `F.obj B`. -/
lemma projective_and_eval_bijective (F : C ⥤ Ab) {B : C} (z : Y.obj B)
    (hz : AllBijective fun A : C ↦ pointMap z A) :
    Projective (freeAb Y) ∧ Bijective fun s : freeAb Y ⟶ F ↦ s B (FreeAbelianGroup.of z) := by
  -- `Y` is represented by `B`, so both claims come from `reprBy B`, the second by Yoneda
  let e : freeAb Y ≅ freeAb (reprBy B) := freeAb.mapIso (isoOfAppBijective _ hz).symm
  -- write `z` as `Y.map (𝟙 B) z`, the form in which the Yoneda equivalence returns it
  rw [← Y.map_id_apply B z]
  exact ⟨e.retract.projective, (e.homFromEquiv.trans (homReprEquiv B F).toEquiv).bijective⟩

namespace Comparison

/-- For `u : Y' ⟶ c.functor ⋙ reprBy A`, which sends a point `y` of `Y' B` to a map
`A ⟶ c.functor B`, the homomorphism `F A → (ℤ[Y'] ⟶ F')` that sends `x` (via the Yoneda bijection
`homReprEquiv A F : (ℤ[reprBy A] ⟶ F) ≃ F A`) to the section taking `y` to
`c.coeffHom B (F.map (u y) x)`. -/
noncomputable def homOfValue : F.obj A →+ (freeAb.obj Y' ⟶ F') :=
  AddMonoidHom.mk' (fun x ↦ freeAbMap u ≫ whiskerLeft c.functor ((homReprEquiv A F).symm x) ≫
    c.coeffHom)
    (by bound)

variable {c} {c' : Comparison F' F''} {α : N' ⟶ c.functor ⋙ N} {α' : N'' ⟶ c'.functor ⋙ N'}

lemma homOfValue_app (x : F.obj A) (B : C') (y : Y'.obj B) :
    c.homOfValue u x B (FreeAbelianGroup.of y) = c.coeffHom B (F.map (u B y).down x) := by
  -- by definition the left side is `c.coeffHom B` applied to `F.map (u B y).down x + 0`
  rw [← add_zero (F.map (u B y).down x)]
  rfl

attribute [instance] subsingleton_of_projective

variable {u}

/-- For `u : Y' ⟶ c.functor ⋙ reprBy A`, the comparison `Hⁿ(ℤ[reprBy A], F) → Hⁿ(ℤ[Y'], F')` is
bijective for all `n` if and only if `c.homOfValue u : F A → (ℤ[Y'] ⟶ F')` is bijective and
`Hⁿ(ℤ[Y'], F') = 0` for all `n ≥ 1`. -/
lemma isBijective_reprBy_iff :
    c.IsBijective (freeAbMap u) ↔
      Bijective (c.homOfValue u) ∧ ∀ n : ℕ, Subsingleton (H (freeAb Y') F' (n + 1)) := by
  -- treat degree zero and the positive degrees separately
  refine Nat.and_forall_add_one.symm.trans (.and ?_ (forall_congr' fun n ↦ ?_))
  · -- in degree zero the classes are morphisms, and the comparison is `c.homOfValue u` by Yoneda
    let e : H (freeAb.obj (reprBy A)) F 0 ≃ F.obj A := homEquiv₀.trans (homReprEquiv A F).toEquiv
    have h_square (x : F.obj A) : c.pull (freeAbMap u) 0 (e.symm x) = mk₀ (c.homOfValue u x) := by
      simp [e, pull, H.map, H.push, mapExtAddHom, mapExactFunctor_mk₀, homOfValue]
    exact (bijective_iff_of_comm_sq h_square e.symm.bijective (mk₀_bijective ..)).symm
  · -- in positive degree the source vanishes, as `freeAb.obj (reprBy A)` is projective
    exact ⟨fun h ↦ h.surjective.subsingleton,
      fun h ↦ ⟨injective_of_subsingleton _, fun y ↦ ⟨0, h.allEq _ y⟩⟩⟩

/-- Let `Y'` be represented by `B` through the point `z`, and let `u z : A ⟶ φ B` (the map under
`ULift`). If `c.coeffHom B ∘ F.map (u z) : F A → F' B` is bijective, the comparison along `u` is
bijective in all degrees. -/
lemma isBijective_of_repr (z : Y'.obj B) (hz : AllBijective fun D : C' ↦ pointMap z D)
    (h_coeff : Bijective fun x : F.obj A ↦ c.coeffHom B (F.map (u B z).down x)) :
    c.IsBijective (freeAbMap u) := by
  obtain ⟨h_proj, h_eval⟩ := projective_and_eval_bijective F' z hz
  -- sections on `Y'` are read at the point `z`, which turns `c.homOfValue u` into `h_coeff`
  have h_hom : Bijective (c.homOfValue u) := by
    rw [← h_eval.of_comp_iff']
    simpa [comp_def, homOfValue_app] using h_coeff
  -- the higher groups vanish, as `freeAb Y'` is projective
  exact isBijective_reprBy_iff.mpr ⟨h_hom, fun n ↦ inferInstance⟩

end Comparison

end BijectiveComparisons

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.DenseSubfunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.GRHReadable.New.Variety.Comparison _root_.Types _root_.CategoryTheory.Types _root_.CategoryTheory.Limits.Types _root_.CategoryTheory.Limits.biprod _root_.CategoryTheory.ShortComplex _root_.CategoryTheory.IsPushout

variable {C : Type _} [Category C] {F} {Y E : C ⥤ Type 1} {U V : Subfunctor Y} {g : E ⟶ Y}

/-- A monomorphism g : E → Y with image U is an equivalence for F exactly when the inclusion
U → Y is one. -/
lemma isCohomEquiv_iff_range [hg : Mono g] (h : range g = U) :
    IsCohomEquiv F (freeAb.map g) ↔ IsCohomEquiv F (freeAb.map U.ι) := by
  -- `g` is the isomorphism `toRange g` onto its range followed by the inclusion of the range
  subst h
  rw [show freeAb.map g = freeAb.map (toRange g) ≫ freeAb.map (range g).ι by
    rw [← Functor.map_comp, toRange_ι]]
  exact comp_iff (of_isIso (freeAb.map (toRange g)))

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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.DirectSum _root_.Function _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.LongExactSeq

variable {C C' : Type 1} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n : ℕ}
  {A : Type _} [Category A] (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ]
  {f : N ⟶ F} {R : Type*} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)}

/-! ### The pointwise tensor product and flat functors -/

/-- Two maps out of a pointwise tensor product `F ⊗ G` are equal if at each object `c` they agree
on the pure tensors `a ⊗ b`. -/
lemma abTensor_hom_ext {f g : abTensor F G ⟶ G'}
    (h_tmul : ∀ (c : C) (a : F.obj c) (b : G.obj c), f c (a ⊗ₜ b) = g c (a ⊗ₜ b)) : f = g :=
  NatTrans.ext (funext fun c ↦ addCommGrp_tensor_hom_ext (h_tmul c))

instance instAdditiveAbFunctorObjFunctorAbTensor : (abTensor F).Additive := ⟨abTensor_hom_ext fun _ _ _ ↦ tmul_add ..⟩

instance instAdditiveAbFunctorObjFunctorFlipAbTensor : (abTensor.flip F).Additive := ⟨abTensor_hom_ext fun _ _ _ ↦ add_tmul ..⟩

instance instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues [HasFlatValues F] : IsExactFunctor (abTensor F) := by
  -- Exactness is tested object by object, where it is the flatness of `F.obj c`.
  have h_exact (S : ShortComplex (AbFunctor C)) (hS : S.Exact) : (S.map (abTensor F)).Exact :=
    (exact_of_app fun c ↦ (HasFlatValues.flat c).lTensor_exact _
      (exact_of_shortComplex_exact (hS.map ((evaluation ..).obj c)))).2
  obtain ⟨_, _⟩ := ((abTensor F).exact_tfae.out 1 3 :).mp h_exact
  exact ⟨⟩

instance instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues [HasFlatValues F] : IsExactFunctor (abTensor.flip F) := by
  -- The same argument, with the flat factor on the right.
  have h_exact (S : ShortComplex (AbFunctor C)) (hS : S.Exact) : (S.map (abTensor.flip F)).Exact :=
    (exact_of_app fun c ↦ (HasFlatValues.flat c).rTensor_exact _
      (exact_of_shortComplex_exact (hS.map ((evaluation ..).obj c)))).2
  obtain ⟨_, _⟩ := ((abTensor.flip F).exact_tfae.out 1 3 :).mp h_exact
  exact ⟨⟩

/-! ### Total cohomology and the Yoneda product -/

namespace TotalH

variable {Φ Ψ} {x : TotalH M N} (r : R) (y : TotalH N F)

attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.comp_of
attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.map_def
/-- For a natural transformation `η : Φ ⟶ Ψ` of exact functors, pushing `Φ x` along `η F` equals
pulling `Ψ x` back along `η N`. -/
lemma naturality (η : Φ ⟶ Ψ) (x : TotalH N F) :
    comp (map Φ x) (homClass (η F)) = pullbackAlong (η N) (map Ψ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n x => simpa [H.push, H.map] using congrArg toTotalH (mapExactFunctor_naturality η x)
  | add x y hx hy => simp_all

/-! ### Reassociated forms -/

/-! ### The exact triangle and representable functors -/

end TotalH

/-! ### External products -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.RelativeChains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- For a subfunctor `U` of `V`, the sequence `0 → ℤ[U] → ℤ[V] → ℤ[V]/ℤ[U] → 0` (inclusion, then the
quotient map `π U`) is short exact. -/
lemma relFreeAb.shortExact (U : Subfunctor V) :
    ∃ w : freeAb.map U.ι ≫ π U = 0, ShortExact ⟨freeAb.map U.ι, π U, w⟩ := by
  -- `delta` exposes `abCoker.π` and `free.map`, whose `Epi` and `Mono` instances the short exact
  -- structure needs; on each value the kernel of the quotient map is the image (`eq_zero_iff`).
  delta π relFreeAb freeAb
  exact ⟨_, ⟨(exact_of_app fun _ x ↦ eq_zero_iff x).2⟩⟩

/-- The inclusion `ℤ[U] → ℤ[V]` is an equivalence for `F` (bijective on all `Ext^n(·, F)`) exactly
when all the relative groups `H^n(V, U) = Ext^n(ℤ[V]/ℤ[U], F)` vanish. -/
lemma relFreeAb.isCohomEquiv_iff_subsingleton_rel (U : Subfunctor V) :
    IsCohomEquiv F (freeAb.map U.ι) ↔ ∀ n : ℕ, Subsingleton (H (relFreeAb U) F n) :=
  isCohomEquiv_iff_subsingleton (S := ⟨freeAb.map U.ι, π U, (shortExact U).1⟩) (shortExact U).2

variable (v : V'' ⟶ V') (u : V' ⟶ V) (h : U'' ≤ U'.preimage v) (h' : U' ≤ U.preimage u)

/-- The classes of the generators `[y]` generate `ℤ[V(A)] / ℤ[U(A)]`. -/
lemma relFreeAb.mem_of_mk_mem {A : C} (S : AddSubgroup (relFreeAb U A))
    (h_gen : ∀ y : V.obj A, mk U y ∈ S) :
    ∀ s : (relFreeAb U).obj A, s ∈ S := by
  rintro ⟨t⟩
  exact t.induction_on S.zero_mem h_gen (fun _ ↦ neg_mem) fun _ _ ↦ add_mem

/-! ### Locally zero functors, locally bijective maps and the transfer -/

end New.Variety

end RelativeChains

/-! ## Gluing relative classes over a finite cover and products of pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.map_map_structureMap _root_.GRHReadable.New.Variety.structureMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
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

section CrystallineTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Adic

variable {p : ℕ} [ThePrime p] (S : Type) [CommRing.{0} S]
  {B k : Type} [CommRing B] [CommRing k] (f : B →+* k)

/-- If `p` is a non-zero-divisor on `B`, the `p`-adic completion `PrincipalCompletion B p` is
`p`-torsion-free and `p`-adically complete. -/
lemma isCompleteTorsionFree_completion (h_reg : IsSMulRegular B p) :
    IsCompleteTorsionFree (PrincipalCompletion B p) where
  regular := isSMulRegular_completion h_reg
  complete := isAdicComplete

end CrystallineTests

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

variable {Φ}

variable (S) [Algebra Ainf T]

/-! ### Cells and p-adic tests -/

namespace PadicTest

end PadicTest

open _root_.GRHReadable.New.Variety.PadicTest _root_.Int

/-! ### Completion, Witt vectors and functors of points -/

/-- The functor sending a commutative S-algebra to its p-adic completion. -/
def algCompletion : CommAlg S ⥤ CommAlg S where
  obj A := CommAlgCat.of S (AdicCompletion (span {(p : A)}) A)
  map {A B} f :=
    CommAlgCat.ofHom ⟨adicMap (I := span {(p : A)}) (J := span {(p : B)}) f.hom.toRingHom
      (by simp), fun s ↦ ext_evalₐ (by simp [evalₐ_adicMap])⟩
  -- The functor laws are checked in each quotient by a power of `p`.
  map_id _ := by
    ext x : 2
    cases x using induction_on
    exact ext_evalₐ (by simp [evalₐ_adicMap])
  map_comp _ _ := by
    ext x : 2
    cases x using induction_on
    exact ext_evalₐ (by simp [evalₐ_adicMap])

variable {p S}

instance instAlgebraAinfOFlat : Algebra Ainf OFlat := constantCoeff.toAlgebra

instance instAlgebraAinfOC : Algebra Ainf OC := (fontaineTheta ..).toAlgebra

/-- For a ring S with a map to W(k), by default S = W(k), the functor sending a k-algebra b to
its p-typical Witt vectors W(b), as an S-algebra. -/
def wittFunctor {k : Type} [CommRing k] (S : Type := WittVector p k) [CommRing S]
    [Algebra S (WittVector p k)] : CommAlg k ⥤ CommAlg S where
  -- `W(b)` is an `S`-algebra through `S → W(k) → W(b)`.
  obj b := @CommAlgCat.of S _ (WittVector p b) _
    ((WittVector.map (algebraMap k b)).comp (algebraMap S (WittVector p k))).toAlgebra
  map f := by
    use map f.hom
    exact fun s ↦ WittVector.ext fun n ↦ f.hom.commutes' _

/-- For an A_inf-algebra T, the functor sending an O^♭-algebra b to the p-adic completion of T
⊗_{A_inf} W(b). -/
abbrev periodAlg : CommAlg OFlat ⥤ CommAlg T :=
  wittFunctor (k := OFlat) ⋙ algBaseChange T ⋙ algCompletion T p

/-- If S is absolutely integrally closed, then for every unit x of S there is a homomorphism χ from
ℚ to Sˣ with χ(1) = x, that is, a compatible system of roots of x. -/
lemma exists_compatible_roots {S : Type} [CommRing S] [h : IsAbsIntegrallyClosed S]
    (x : Additive Sˣ) : ∃ χ : ℚ →+ Additive Sˣ, χ 1 = x := by
  -- Units of `S` have `k`-th roots, so `Sˣ` is a divisible group, that is, an injective `ℤ`-module.
  have h_root {k : ℕ} (hk : k ≠ 0) (y : Additive Sˣ) : ∃ z : Additive Sˣ, k • z = y := by
    have : NeZero k := ⟨hk⟩
    obtain ⟨z, hz⟩ : ∃ z : S, z ^ k = (y.toMul : S) := IsAbsIntegrallyClosed.exists_pow_eq k _
    exact ⟨.ofMul (.ofPow _ z hk hz), Units.ext hz⟩
  let h_div_nat : DivisibleBy (Additive Sˣ) ℕ := divisibleByOfSMulRightSurj _ ℕ h_root
  let h_div_int : DivisibleBy (Additive Sˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  -- Extend `n ↦ n • x` from `ℤ` to `ℚ`.
  obtain ⟨χ, hχ⟩ : ∃ χ : ℚ →+ Additive Sˣ, χ.comp (Int.castAddHom ℚ) = zmultiplesHom _ x :=
    (Module.Baer.of_divisible _).extension_property_addMonoidHom _ Int.cast_injective _
  exact ⟨χ, by simpa using DFunLike.congr_fun hχ 1⟩

end PadicTests

/-!
## Flatness, reduction modulo an element and Witt vectors

* `New.Variety.pFlat`: the nonzero nonunit p♭ = ξ mod p of O♭. `New.Variety.IsPerfectTorsionFree` is
  the class of perfect, p♭-torsion-free O♭-algebras.
-/

section ReductionModP

open _root_.PrimeSpectrum _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.Function _root_.Module _root_.LinearMap _root_.WittVector _root_.Module.Flat _root_.GRHReadable.New.Period.Ainf _root_.TensorProduct.AlgebraTensorModule _root_.LocallyConstant _root_.GRHReadable.Nat _root_.Nat _root_.ZMod _root_.IsSMulRegular _root_.AlgebraicGeometry.StructureSheaf

variable (M S : Type _) {S' Λ : Type*} [CommRing M] [CommRing S] [CommRing S'] [Algebra M S]
  [AddCommGroup Λ] {f : S →+* S'} {p : ℕ} [ThePrime p]

/-! ### Locally constant functions on the prime spectrum -/

/-! ### The element p♭ -/

/-- The element p♭ = ξ mod p of O^♭ = A_inf/p, the zeroth Witt coefficient of ξ. -/
def pFlat : OFlat := constantCoeff xi

/-- The O^♭-algebra b is perfect and p♭-torsion-free, where p♭ = ξ mod p (`New.Variety.pFlat`). -/
abbrev IsPerfectTorsionFree (b : CommAlg OFlat) : Prop := PerfectRing b p ∧ IsSMulRegular b pFlat

/-! ### Reduction modulo an integer, flatness and torsion -/

/-- The map f: A → B is surjective, and f(x) = 0 exactly when x = m·y for some y. -/
def IsReductionMod {R A B : Type*} [SMul R A] [Zero B] (m : R) (f : A → B) : Prop :=
  Surjective f ∧ Exact (m • ·) f

/-- For a reduction map `g` modulo `m` (`New.Variety.IsReductionMod`), `g x = 0` exactly when
`x = m • y` for some `y`. -/
lemma IsReductionMod.exact {R A B : Type*} [SMul R A] [Zero B] {m : R} {g : A → B}
    (h_red : IsReductionMod m g) : Exact (m • ·) g := h_red.right

lemma subsingleton_wittVector {q : ℕ} {R : Type*} [CommRing R] [Subsingleton R] :
    Subsingleton (WittVector q R) :=
  ⟨fun x y ↦ WittVector.ext fun n ↦ Subsingleton.elim (x.coeff n) (y.coeff n)⟩

/-- For a perfect algebra `S` over a domain `M` of characteristic `p`, the zeroth Witt coefficient
`W(S) → S` is reduction modulo `p` (`New.Variety.IsReductionMod`). -/
lemma isReductionMod_constantCoeff [IsDomain M] [CharP M p] [PerfectRing S p] :
    IsReductionMod p (constantCoeff : WittVector p S →+* S) := by
  refine ⟨constantCoeff_surjective p, ?_⟩
  cases subsingleton_or_nontrivial S
  · have : Subsingleton (WittVector p S) := subsingleton_wittVector
    simp [Exact, nontriviality]
  · -- Now `S` has characteristic `p`, and the kernel is the `x` with `x.coeff 0 = 0`.
    have : CharP S p := .of_ringHom_of_ne_zero (algebraMap M S) p NeZero.out
    simp [Exact, mul_comm, ← mem_span_singleton', mem_span_p_iff_coeff_zero_eq_zero]

/-- For a perfect algebra `S` over a domain `M` of characteristic `p`, the Witt vectors `W(S)` have
no `p`-torsion and are `p`-adically complete. -/
lemma isCompleteTorsionFree_wittVector [IsDomain M] [CharP M p] [PerfectRing S p] :
    IsCompleteTorsionFree (WittVector p S) := by
  cases subsingleton_or_nontrivial S
  · have : Subsingleton (WittVector p S) := subsingleton_wittVector
    exact ⟨.of_right_eq_zero_of_smul (by simp [nontriviality]), inferInstance⟩
  · have : CharP S p := .of_ringHom_of_ne_zero (algebraMap M S) p NeZero.out
    refine ⟨.of_right_eq_zero_of_smul ?_, inferInstance⟩
    simpa [mul_comm] using eq_zero_of_p_mul_eq_zero

/-- For a perfect algebra `S` over a domain `M` of characteristic `p`, the kernel of the zeroth
Witt coefficient `W(S) → S` is the ideal generated by `p`. -/
lemma ker_constantCoeff_eq_span_p [IsDomain M] [CharP M p] [PerfectRing S p] :
    RingHom.ker (constantCoeff : WittVector p S →+* S) = span {(p : WittVector p S)} := by
  -- The kernel consists of the multiples of `p`.
  ext x
  simpa [mem_span_singleton', mul_comm] using (isReductionMod_constantCoeff M S).exact x

/-- For a perfect algebra `S` over a domain `M` of characteristic `p`, a Witt vector is a multiple
of `p ^ k` exactly when its first `k` coefficients vanish. -/
lemma coeff_lt_eq_zero_iff_exists_p_pow_smul_eq [IsDomain M] [CharP M p] [PerfectRing S p]
    (k : ℕ) (x : WittVector p S) :
    (∀ i < k, x.coeff i = 0) ↔ ∃ y : WittVector p S, p ^ k • y = x := by
  cases subsingleton_or_nontrivial S
  · have : Subsingleton (WittVector p S) := subsingleton_wittVector
    simp [nontriviality]
  · have : CharP S p := .of_ringHom_of_ne_zero (algebraMap M S) p NeZero.out
    simp [mul_comm, ← mem_span_singleton', mem_span_p_pow_iff_le_coeff_eq_zero]

/-- Four facts on the Witt vectors `W(S)` of a perfect algebra `S` over a domain `M` of
characteristic `p`, bundled: `New.Variety.isReductionMod_constantCoeff`,
`New.Variety.isCompleteTorsionFree_wittVector`, `New.Variety.ker_constantCoeff_eq_span_p` and
`New.Variety.coeff_lt_eq_zero_iff_exists_p_pow_smul_eq`. -/
lemma isReductionMod_constantCoeff_and_isCompleteTorsionFree [IsDomain M] [CharP M p]
    [PerfectRing S p] :
    IsReductionMod p (constantCoeff : WittVector p S →+* S) ∧
    IsCompleteTorsionFree (WittVector p S) ∧
    RingHom.ker (constantCoeff : WittVector p S →+* S) = span {↑p} ∧
    ∀ (k : ℕ) (x : WittVector p S),
      (∀ i < k, x.coeff i = 0) ↔ ∃ y : WittVector p S, p ^ k • y = x :=
  ⟨isReductionMod_constantCoeff M S, isCompleteTorsionFree_wittVector M S,
    ker_constantCoeff_eq_span_p M S, coeff_lt_eq_zero_iff_exists_p_pow_smul_eq M S⟩

variable {S M M' L : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup M']
  [Module S M'] [AddCommGroup L] [Module S L] (f : M →ₗ[S] M') {m : ℕ}

/-- The element `p♭ = ξ mod p` of `O^♭` is not a unit, since `ξ` is prime in `A_inf` and a Witt
vector is a unit exactly when its zeroth coefficient is. -/
lemma not_isUnit_pFlat : ¬IsUnit pFlat := prime_xi.not_isUnit ∘ isUnit_iff_isUnit_constantCoeff.mpr

/-- Two additive maps out of `M ⊗[S] L`, bundled in any type `F` of additive maps, are equal if
they agree on pure tensors. -/
lemma tmul_ext {P F : Type*} [AddCommGroup P] [FunLike F (M ⊗[S] L) P]
    [AddMonoidHomClass F (M ⊗[S] L) P] {f g : F}
    (h_tmul : ∀ (m : M) (x : L), f (m ⊗ₜ x) = g (m ⊗ₜ x)) : f = g := by
  refine DFunLike.ext f g fun y ↦ ?_
  induction y with
  | tmul m x => exact h_tmul m x
  | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- Let `S` be a domain and `π` an element such that every nonzero element of `S` divides some power
of `π`. Then an `S`-module without `π`-torsion is torsion-free. -/
lemma isTorsionFree_of_dvd_pow [IsDomain S] {π : S} (hπ_reg : IsSMulRegular L π)
    (h_dvd : ∀ {t : S}, t ≠ 0 → ∃ n : ℕ, t ∣ π ^ n) : IsTorsionFree S L := by
  -- A nonzero `t` divides some `π ^ n`, which is regular on `L`; so is every factor of it.
  refine ⟨fun t ht ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := h_dvd ht.ne_zero
  have h_reg : IsSMulRegular L (s * t) := by simpa only [hs, mul_comm] using hπ_reg.pow n
  exact h_reg.of_mul

/-- Let O = S/m and M' = M/m (`New.Variety.IsReductionMod`), with M' flat over O. If the S-modules M
and L have no m-torsion, then L ⊗_S M has no m-torsion either. -/
lemma isSMulRegular_tensor_of_flat_mod {O : Type} [CommRing O] [Algebra S O] [Module O M']
    [IsScalarTower S O M'] [Flat O M'] (hO_red : IsReductionMod m (Algebra.linearMap S O))
    (hf_red : IsReductionMod m f) (hM_reg : IsSMulRegular M m) (hL_reg : IsSMulRegular L m) :
    IsSMulRegular (L ⊗[S] M) m := by
  -- Present `L` as a quotient `π` of a free module, with `ι` the inclusion of its kernel. The lemma
  -- `lTensor_injective_of_exact_of_exact_of_rTensor_injective` is the balancing of `Tor₁`:
  -- it is used to get `Tor₁(O, L) = 0`, and then to pass from `Tor₁(L, M') = 0` to the claim.
  obtain ⟨hO_surj, hO_exact⟩ := hO_red
  obtain ⟨hf_surj, hf_exact⟩ := hf_red
  simp only [← cast_smul_eq_nsmul S, IsSMulRegular] at hO_exact hf_exact hM_reg hL_reg ⊢
  let π : (L →₀ S) →ₗ[S] L := Finsupp.linearCombination S _root_.id
  let ι : LinearMap.ker π →ₗ[S] L →₀ S := (LinearMap.ker π).subtype
  have hπ : Surjective π := Finsupp.linearCombination_id_surjective S L
  have h_exact : Exact ι π := exact_subtype_ker_map π
  -- `O = S / m` and `L` has no `m`-torsion.
  have hO_inj : Function.Injective (ι.lTensor O) :=
    lTensor_injective_of_exact_of_exact_of_rTensor_injective (f₁ := .mul S S m) hO_exact hO_surj
      h_exact hπ (IsSMulRegular.lTensor _ hL_reg) (by simp [ι])
  -- `M' ⊗ – = M' ⊗[O] (O ⊗ –)` by `cancelBaseChange`, and `M'` is flat over `O`.
  have hM'_inj : Function.Injective (ι.lTensor M') := by
    have h_comp : Function.Injective
        ((cancelBaseChange S O O M' _).toLinearMap ∘ₗ lTensor O M' (lTensor O O ι)) :=
      (cancelBaseChange S O O M' _).injective.comp
        (lTensor_preserves_injective_linearMap (ι.baseChange O) hO_inj)
    rwa [← lTensor_comp_cancelBaseChange, coe_comp, LinearEquiv.coe_coe,
      EquivLike.injective_comp] at h_comp
  -- `M' = M / m`, `M` has no `m`-torsion, and free modules are flat.
  have h_smul_inj : Function.Injective ((DistribSMul.toLinearMap S M (m : S)).lTensor L) :=
    lTensor_injective_of_exact_of_exact_of_rTensor_injective h_exact hπ hf_exact hf_surj
      ((lTensor_inj_iff_rTensor_inj M' ι).mp hM'_inj)
      (lTensor_preserves_injective_linearMap _ hM_reg)
  rwa [lTensor_smul_action] at h_smul_inj

end ReductionModP

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.CohomologyBaseChange
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

/-! ## Base change of algebras as left adjoint to restriction of scalars -/

section BaseChangeAdjunction

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ConcreteCategory

variable {C k S : Type _} [Category C] [CommRing k] [CommRing S] [Algebra k S]

/-- Base change from commutative k-algebras to commutative S-algebras is left adjoint to
restriction of scalars. -/
def algBaseChangeAdj : algBaseChange S ⊣ restrictAlg k S :=
  Adjunction.mkOfHomEquiv
    { -- `S`-algebra maps `S ⊗ A → B` correspond to `k`-algebra maps `A → B` (`AlgHom.liftEquiv`,
      -- with the `k`-algebra structure on `B` given by restriction of scalars; type class search
      -- does not find it, so it is left to unification and the scalar tower is given explicitly)
      homEquiv A B :=
        homEquiv.trans (Equiv.symm (homEquiv.trans
          (@AlgHom.liftEquiv k S A B _ _ _ _ _ _ _ (_) (IsScalarTower.of_compHom k S B))))
      -- both sides agree on pure tensors
      homEquiv_naturality_left_symm _ _ := ext (tmul_ext fun _ _ ↦ by rfl) }

/-- For functors X to k-algebras and Y to S-algebras, the bijection between natural S-algebra maps
S ⊗_k X → Y and natural k-algebra maps X → Y. Its inverse sends β to the map s ⊗ a ↦ s • β a. -/
abbrev baseChangeTranspose :
    (X : C ⥤ CommAlg k) → (Y : C ⥤ CommAlg S) →
      (((Functor.whiskeringRight C (CommAlg k) (CommAlg S)).obj (algBaseChange S)).obj X ⟶ Y) ≃
        (X ⟶ ((Functor.whiskeringRight C (CommAlg S) (CommAlg k)).obj (restrictAlg k S)).obj Y) :=
  ((algBaseChangeAdj (k := k) (S := S)).whiskerRight C).homEquiv

end BaseChangeAdjunction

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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- Let `S` be a short exact sequence of functors, `α : A ⟶ B` a monomorphism, and `a : S.X₁ ⟶ A`,
`b : S.X₂ ⟶ B` with `a ≫ α = S.f ≫ b`. Then there is a map `c : S.X₃ ⟶ cokernel α` that
commutes with the quotient maps, and the class of `S` followed by `a` is `c` followed by the class
of the sequence `A → B → cokernel α`. -/
lemma exists_cokernel_map_extClass {S : ShortComplex (AbFunctor C)} (hS : S.ShortExact)
    {A B : AbFunctor C} (α : A ⟶ B) [Mono α] (a : S.X₁ ⟶ A) (b : S.X₂ ⟶ B)
    (h_square : a ≫ α = S.f ≫ b) :
    ∃ c : S.X₃ ⟶ cokernel α,
      S.g ≫ c = b ≫ cokernel.π α ∧
      hS.extClass.comp (mk₀ a) (add_zero 1) =
        (mk₀ c).comp (ShortExact.mk (exact_cokernel α)).extClass (zero_add 1) := by
  have hS_epi : Epi S.g := hS.epi_g
  -- `S.f ≫ b = a ≫ α` dies in the cokernel of `α`
  obtain ⟨c, hc⟩ := hS.exact.desc' (b ≫ cokernel.π α) (by simp [← reassoc_of% h_square])
  exact ⟨c, hc, hS.extClass_naturality ⟨exact_cokernel α⟩ ⟨a, b, c, h_square, hc.symm⟩⟩

/-- Let `0 → Ψ K → Ξ K → Φ K → 0` (maps `i`, `p`) be short exact for every `K`, with `Φ`, `Ψ`
exact and `Ξ` additive, and let `T` be a short exact sequence of functors. In the 3 × 3 diagram
with these rows for the three terms of `T`, the two composites of connecting classes from
`Φ T.X₃` to `Ψ T.X₁` in `Ext²` differ by a sign. -/
lemma extClass_anticomm {Ψ Ξ Φ : AbFunctor C ⥤ AbFunctor C} [IsExactFunctor Φ] [IsExactFunctor Ψ]
    [Ξ.Additive] {i : Ψ ⟶ Ξ} {p : Ξ ⟶ Φ} {hw_zero : ∀ K : AbFunctor C, i.app K ≫ p.app K = 0}
    (h_row : ∀ K : AbFunctor C, ShortExact ⟨i.app K, p.app K, hw_zero K⟩)
    {T : ShortComplex (AbFunctor C)} (hT : T.ShortExact) :
    (hT.map_of_exact Φ).extClass.comp (h_row T.X₁).extClass (rfl : 1 + 1 = 2) =
      -(h_row T.X₃).extClass.comp (hT.map_of_exact Ψ).extClass rfl := by
  have h_mono (K : AbFunctor C) : Mono (i.app K) := (h_row K).mono_f
  have h_epi (K : AbFunctor C) : Epi (p.app K) := (h_row K).epi_g
  have hT_mono : Mono T.f := hT.mono_f
  -- Both classes that end in `Ψ.obj T.X₁` are pulled back from the class of the diagonal
  -- monomorphism `α`, along maps `u` and `v` to its cokernel.
  let α : Ψ.obj T.X₁ ⟶ Ξ.obj T.X₂ := Ψ.map T.f ≫ i.app T.X₂
  obtain ⟨u, hu : p.app T.X₁ ≫ u = Ξ.map T.f ≫ cokernel.π α, hu_class⟩ :=
    exists_cokernel_map_extClass (h_row T.X₁) α (𝟙 _) (Ξ.map T.f) (by simp [α])
  obtain ⟨v, hv : Ψ.map T.g ≫ v = i.app T.X₂ ≫ cokernel.π α, hv_class⟩ :=
    exists_cokernel_map_extClass (hT.map_of_exact Ψ) α (𝟙 _) (i.app T.X₂) (Category.id_comp α)
  -- Push the row at `T.X₃` out along `v`; this compares its class with that of `inl`.
  obtain ⟨c, hc : p.app T.X₃ ≫ c = inr v (i.app T.X₃) ≫ cokernel.π (inl v (i.app T.X₃)),
      hc_class⟩ :=
    exists_cokernel_map_extClass (h_row T.X₃) (inl v (i.app T.X₃)) v (inr v (i.app T.X₃)) condition
  -- The column of `Φ` maps to the same pushed-out sequence, by `u`, `b` and `-c`. The sign comes
  -- from the difference that defines `b`.
  have h_desc : i.app T.X₂ ≫ (cokernel.π α ≫ pushout.inl v (i.app T.X₃) -
      Ξ.map T.g ≫ pushout.inr v (i.app T.X₃)) = 0 := by
    simp [← reassoc_of% hv, condition]
  obtain ⟨b, hb⟩ : ∃ b : Φ.obj T.X₂ ⟶ pushout v (i.app T.X₃), p.app T.X₂ ≫ b =
      cokernel.π α ≫ pushout.inl v (i.app T.X₃) - Ξ.map T.g ≫ pushout.inr v (i.app T.X₃) :=
    (h_row T.X₂).exact.desc' _ h_desc
  have h_left : u ≫ pushout.inl v (i.app T.X₃) = Φ.map T.f ≫ b := by
    simp [← cancel_epi (p.app _), ← p.naturality_assoc, hb, reassoc_of% hu, ← Ξ.map_comp_assoc]
  have h_right : b ≫ cokernel.π (pushout.inl v (i.app T.X₃)) = Φ.map T.g ≫ (-c) := by
    simp [← cancel_epi (p.app _), ← p.naturality_assoc, hc, reassoc_of% hb]
  have h_column : (hT.map_of_exact Φ).extClass.comp (mk₀ u) (add_zero 1) =
      (mk₀ (-c)).comp (ShortExact.mk (exact_cokernel (pushout.inl v (i.app T.X₃)))).extClass
        (zero_add 1) :=
    (hT.map_of_exact Φ).extClass_naturality ⟨exact_cokernel _⟩ ⟨u, b, -c, h_left, h_right⟩
  -- With `ε`, `ε'` the classes of `α` and `inl`, both sides are `-c` followed by `ε'` and `ε`.
  -- Write the two classes through `α` as `u`, `v` followed by `ε`, then move `-c` across.
  rw [comp_mk₀_id] at hu_class hv_class
  rw [hu_class, hv_class]
  simp [← comp_assoc_of_second_deg_zero, h_column, hc_class]

/-- Let `Φ`, `Ψ` be exact functors and `Ξ` an additive functor to `AbFunctor C`, with natural maps
`i : Ψ ⟶ Ξ` and `p : Ξ ⟶ Φ` such that `0 → ΨK → ΞK → ΦK → 0` is short exact for every `K`. For `x`
in `Ext^a(F,G)`, `Φ(x)` followed by the extension class at `G` equals `(−1)^a` times the extension
class at `F` followed by `Ψ(x)`, in total Ext. -/
lemma TotalH.extClass_sign_comm {Ψ Ξ Φ : (C ⥤ Ab) ⥤ AbFunctor C} [IsExactFunctor Φ]
    [IsExactFunctor Ψ] [Ξ.Additive] {i : Ψ ⟶ Ξ} {p : Ξ ⟶ Φ}
    {hw_zero : ∀ K : C ⥤ Ab, i.app K ≫ p.app K = 0}
    (h_row : ∀ K : C ⥤ Ab, ShortExact ⟨i.app K, p.app K, hw_zero K⟩) {a : ℕ} (x : H F G a) :
    comp (map Φ (DirectSum.of (H F G) a x)) (h_row G).extClass.toTotalH =
      (-1) ^ a • comp (h_row F).extClass.toTotalH (map Ψ x.toTotalH) := by
  -- Induction on the degree: `x` is a map `f`, or a class followed by the class of a short
  -- exact sequence `T`. In degree zero the claim is the naturality of the rows in `f`.
  induction x with
  | h₀ G f =>
    have h_nat : (h_row F).extClass.comp (mk₀ (Ψ.map f)) (add_zero 1) =
        (mk₀ (Φ.map f)).comp (h_row G).extClass (zero_add 1) :=
      (h_row F).extClass_naturality (h_row G)
        ⟨Ψ.map f, Ξ.map f, Φ.map f, i.naturality f, p.naturality f⟩
    simp [comp_of, h_nat, mapExactFunctor_mk₀]
  | h T hT n x ih =>
    -- compose `ih` with the class of `Ψ T`; passing the class of `T` costs one more sign
    calc comp (map Φ (DirectSum.of (H F T.X₁) (n + 1) (x.comp hT.extClass rfl)))
          (h_row T.X₁).extClass.toTotalH
        = comp (map Φ (DirectSum.of (H F T.X₃) n x))
            (comp (h_row T.X₃).extClass.toTotalH (-map Ψ hT.extClass.toTotalH)) := by
          -- `extClass_anticomm` for `T`, in the total Ext groups
          have h_anti :
              comp (map Φ (DirectSum.of (H T.X₃ T.X₁) 1 hT.extClass))
                  (h_row T.X₁).extClass.toTotalH =
                -comp (h_row T.X₃).extClass.toTotalH (map Ψ hT.extClass.toTotalH) := by
            simp [comp_of, mapExactFunctor_extClass, extClass_anticomm h_row hT]
          simp only [← comp_of, map_comp, comp_assoc, h_anti, map_neg]
      _ = comp ((-1) ^ n • comp (h_row F).extClass.toTotalH (map Ψ x.toTotalH))
            (-map Ψ hT.extClass.toTotalH) := comp_assoc_of_eq ih _
      _ = (-1) ^ (n + 1) • comp (h_row F).extClass.toTotalH
            (map Ψ (x.comp hT.extClass rfl).toTotalH) := by
          simp [← comp_of, map_comp, pow_add, comp_assoc]

/-- If `f ≫ g = 0`, the maps `f` and `g` tensored pointwise with `K` also compose to zero. -/
lemma abTensor_flip_map_app_comp_eq_zero {E : AbFunctor C} {f : G' ⟶ E} {g : E ⟶ G}
    (hfg : f ≫ g = 0) (K : AbFunctor C) :
    (abTensor.flip.map f).app K ≫ (abTensor.flip.map g).app K = 0 :=
  -- `(abTensor.flip.map f).app K` is `(abTensor.obj K).map f` by definition.
  (ShortComplex.map ⟨f, g, hfg⟩ (abTensor.obj K)).zero

/-- A short exact sequence 0 → G' → E → G → 0 of functors to abelian groups, G with flat values,
stays short exact after pointwise tensor product with any K. -/
lemma abTensor_shortExact [HasFlatValues G] {E : AbFunctor C} {f : G' ⟶ E} {g : E ⟶ G}
    {hfg : f ≫ g = 0} (hS : ShortExact (ShortComplex.mk f g hfg)) (K : AbFunctor C) :
    ShortExact (ShortComplex.mk ((abTensor.flip.map f).app K) ((abTensor.flip.map g).app K)
      (abTensor_flip_map_app_comp_eq_zero hfg K)) := by
  -- At each object `c` the sequence is a short exact sequence of abelian groups. Tensoring is right
  -- exact, and it keeps the first map injective because the quotient `G.obj c` is flat.
  have h_at (c : C) :
      ((ShortComplex.mk f g hfg).map ((evaluation C AddCommGrpCat).obj c)).ShortExact :=
    hS.map_of_exact _
  have h_surj (c : C) : Function.Surjective (g.app c).hom.toIntLinearMap :=
    (h_at c).ab_surjective_g
  have h_exact (c : C) :
      Function.Exact (f.app c).hom.toIntLinearMap (g.app c).hom.toIntLinearMap :=
    LongExactSeq.exact_of_shortComplex_exact (h_at c).exact
  refine (shortExact_of_app (fun c ↦ ?_) (fun c ↦ ?_) fun c ↦ ?_).2
  · have hG_flat : Module.Flat ℤ (G.obj c) := HasFlatValues.flat c
    exact lTensor_injective_of_exact_of_flat _ (h_surj c) _ (h_at c).ab_injective_f (h_exact c) _
  · exact lTensor_exact (K.obj c) (h_exact c) (h_surj c)
  · exact lTensor_surjective (K.obj c) (h_surj c)

/-! ### Cocycles and their extension classes -/

namespace Cocycle

variable (D : Cocycle F G)

lemma shortExact_extension : D.extension.ShortExact := by
  -- at each object `c` the sequence is `G c → G c × F c → F c`, by `inl` and `snd`
  refine (shortExact_of_app (fun c ↦ ?_) (fun c ↦ ?_) fun c ↦ ?_).2 <;> aesop_cat

end Cocycle

end New.Variety

/-!
## Contraction of exterior algebras along a semilinear map

* `New.Variety.contraction_one`, `New.Variety.contraction_ι_mul`: the recursion that determines
  `New.Variety.contraction φ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.TorsionTheories
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tensoring degree-two classes; cohomology theories with ℓ-torsion coefficients

The file works in categories of functors to abelian groups. First, a class in `Ext² (N, K)` between
functors with flat values is restricted along any functor and tensored with any abelian-group-valued
functor, compatibly (`New.Variety.exists_isTensorClass`). Then the cohomology of a space over `X` is
computed on the category of elements of `X`. Last, the file treats cohomology theories with
`ℓ`-torsion coefficients on categories over the test rings, families of ideals, and the theory of
locally constant functions.

## Main definitions and results

* `New.Variety.IsTensorClass`, `New.Variety.exists_isTensorClass`: a family of classes that extends
  `S ⊗ ξ` from functors `S` with flat values to all functors, and its existence.
* `New.Variety.hasUniversalPoints_elements`,
  `New.Variety.isBijective_relFreeAb_tautologicalSection`, `New.Variety.sliceEquiv`: cohomology of a
  space over `X` is computed on the category of elements of `X` (`New.Variety.elementsProj`).
* `New.Variety.InvertsPrime`, `New.Variety.TestOver`: a local absolutely integrally closed ring `A`
  in which `ℓ` is invertible, and the category of test rings over `A`.
* `New.Variety.TorsionCoeff`, `New.Variety.Theory`: coefficients with Zariski descent, and theories,
  where classes also extend from closed loci. `New.Variety.Theory.locallyConstant` is the theory of
  locally constant functions.
* `New.Variety.IdealFamily`, `New.Variety.Theory.onZeros`: a compatible family of ideals, and the
  coefficient that sees only the locus where it is zero.
* `New.Variety.IdealFamily.isCohomEquiv_constToZeros`,
  `New.Variety.TorsionCoeff.pullbackAlong_oneLocConst_surjective`: the map from `ℤ/ℓ` relative to
  the locus where the ideal is the unit ideal to the locally constant functions on the zero locus is
  an equivalence for coefficients with Zariski descent, provided the locally constant functions
  along `g` underlie a theory `Θ`; hence every class on the constant functor `ℤ` with coefficients
  in a `TorsionCoeff g` (killed by `ℓ`, with Zariski descent) comes from one on the locally constant
  functions to `ℤ/ℓ`.

Notions from other files:
* `New.Variety.HasFlatValues F`: every value of `F` is a flat `ℤ`-module.
* `New.Variety.restrictAlong φ`, `New.Variety.freeAb`: the functor `N ↦ N ∘ φ`, and the functor
  sending a set-valued functor `Y` to `ℤ[Y]`, the free abelian group on `Y(A)` at each `A`.
* `New.Variety.relFreeAb U`, `New.Variety.abCoker α`: the functor `ℤ[V]/ℤ[U]` for `U ⊆ V`, whose Ext
  groups are the relative cohomology of `(V, U)`; the cokernel of `α`, formed objectwise.
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.Comparison`: a functor φ : C' → C with a map F∘φ → F'; it `IsBijective` along α :
  N' → N∘φ if Ext^n(N, F) → Ext^n(N', F') is bijective for all n. `HasUniversalPoints u`, a
  sufficient condition: the fibres of u over points are representable, with the same coefficients.
* `New.Variety.IsCohomDense`, `New.Variety.HasZariskiDescent`: `U ⊆ Y` is dense for `F` if, for
  every point `h_A → Y`, the inclusion of the preimage of `U` induces bijections on Ext with
  coefficients `F`; `F` has Zariski descent if every `U` that contains `Y` near each maximal ideal
  (`New.Variety.IsZariskiLocallyTop`) is dense for `F`.

## Relation to the literature

Known result: Cup product with a degree-two class and closed supports, for mod-ℓ cohomology as Ext.
Only the formal set-up is given, for Ext on test rings. It consists of ℓ-torsion coefficient
theories with closed supports cut out by families of ideals, and a degree-two class between flat
functors tensored with every functor. No Chern class, Künneth formula, Gysin map or Poincaré duality
is stated here. Source: for the setting, Milne, Étale Cohomology, Ch. VI.

See also `Lib.Cohomology.Etale.FilteredLimits` and `Lib.PadicComparison.Duality.GoodPairs`.
-/

noncomputable section

namespace New.Variety

/-!
## Tensoring a degree 2 class between flat functors with every functor

A class `ξ` in `Ext² (N, K)` between functors with flat values is written as a product of two
extension classes of short exact sequences that stay exact after tensoring, and a map.

Conventions: `New.Variety.AbFunctor` is the category of covariant functors to abelian groups,
`New.Variety.H` is `Ext` in it, `New.Variety.TotalH` the sum over all degrees with the Yoneda
product `New.Variety.TotalH.comp`, and `New.Variety.abTensor` the pointwise tensor product.
-/

section TensoringClasses

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.New.Variety.TotalH _root_.AddCommGrpCat

variable {C : Type 1} [Category.{0} C] {N K : AbFunctor C}
set_option backward.isDefEq.respectTransparency false

/-- The constant functor on C with value the one-point set. -/
abbrev onePointFunctor (C : Type*) [Category C] : C ⥤ Type 1 := Functor.const C PUnit.{2}

/-- For `ρ : ℤ[pt] ⟶ K`, that is, a family of elements `ρ [pt]` of the values of `K` compatible
with the maps of `K`, the map `S ⟶ S ⊗ K`, `x ↦ x ⊗ ρ [pt]`, natural in `S`. -/
def tensorPoint (ρ : freeAb.obj (onePointFunctor C) ⟶ K) :
    𝟭 (AbFunctor C) ⟶ abTensor.flip.obj K where
  app S :=
    { app c :=
        ofHom ((TensorProduct.mk ℤ (S.obj c) (K.obj c)).flip
          (ρ.app c (FreeAbelianGroup.of ⟨⟩))).toAddMonoidHom
      naturality c c' f := by
        -- The elements `ρ.app c (.of ⟨⟩)` are compatible with the maps of `K`; so on `x` both
        -- sides are `S.map f x ⊗ K.map f (ρ [pt])`, by the definition of `abTensor`.
        rw [show ρ.app c' (.of ⟨⟩) = K.map f (ρ.app c (.of ⟨⟩)) from ρ.naturality_apply f (.of ⟨⟩)]
        rfl }

/-- A family of classes in `Ext² (S ⊗ φ^* N, S ⊗ φ^* K)`, one for every functor `φ : D ⥤ C` and
every functor `S` from `D` to abelian groups; `φ^* N` is `φ ⋙ N`. -/
abbrev TensorClassFamily (N K : AbFunctor C) : Type 2 :=
  ∀ (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S : AbFunctor D),
    H ((abTensor.flip.obj (φ ⋙ N)).obj S) ((abTensor.flip.obj (φ ⋙ K)).obj S) 2

/-- The family `h` extends `(φ, S) ↦ S ⊗ φ^* ξ` from flat `S` to all `S`, compatibly with classes
between the functors `S` and with restriction. The equations are in total cohomology. -/
structure IsTensorClass [HasFlatValues N] [HasFlatValues K] (ξ : H N K 2)
    (h : TensorClassFamily N K) : Prop where
  /-- For a class `y` from `S` to `S'`, `y ⊗ φ^* N` followed by `h D φ S'` is `h D φ S` followed
  by `y ⊗ φ^* K`. -/
  comm (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S S' : AbFunctor D) (y : TotalH S S') :
    comp (map (abTensor.flip.obj (φ ⋙ N)) y) (h D φ S').toTotalH =
      comp (h D φ S).toTotalH (map (abTensor.flip.obj (φ ⋙ K)) y)
  /-- For flat `S` the class is `ξ`, restricted along `φ` and tensored with `S`. -/
  eq_of_flat (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S : AbFunctor D) [HasFlatValues S] :
    (h D φ S).toTotalH = map (abTensor.obj S) (map (restrictAlong φ) ξ.toTotalH)
  /-- The classes are compatible with restriction along a further functor `ψ : E ⥤ D`. -/
  restrict (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S : AbFunctor D)
    (E : Type 1) [Category.{0} E] (ψ : E ⥤ D) :
    map (restrictAlong ψ) (h D φ S).toTotalH = (h E (ψ ⋙ φ) (ψ ⋙ S)).toTotalH

end TensoringClasses

/-! ## Slices, torsion coefficients, families of ideals and theories -/

section Theories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.QuotientAddGroup _root_.AddCommGrpCat _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.CategoryTheory.CategoryOfElements _root_.GRHReadable.Ideal _root_.Ideal _root_.CommAlgCat _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.Subtype

export CartesianMonoidalCategory (toUnit)

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type 1} [Category C] [Category C']
  {F G M N : AbFunctor C} {α : M ⟶ N} {X E : C ⥤ Type 1} (φ : C' ⥤ C) {F' N' : AbFunctor C'}
  {c : Comparison F F'}

/-! ### A sieve cut out by a map to an acyclic object -/

/-! ### Slices: the category of elements of a set-valued functor -/

/-- For a section q of a set-valued functor X, the morphism from the constant one-point functor
to X sending the point at c to q(c). -/
def sectionMap (q : X.sections) : onePointFunctor C ⟶ X := X.sectionsEquivHom PUnit.{2} q

/-- For a set-valued functor X on C, the projection (c, x) ↦ c to C from the category of elements of
X, whose objects are the pairs (c, x) with x ∈ X(c). -/
abbrev elementsProj (X : C ⥤ Type 1) : X.Elements ⥤ C := CategoryOfElements.π X

lemma bijective_map_id (G : AbFunctor C) (b : C) :
    Bijective fun v : G.obj b ↦ G.map (𝟙 b) v := by
  rw [G.map_id]
  exact bijective_id

/-- For an element a = (c, x) of E, the forgetful map from morphisms out of a to morphisms out of c
has universal points (`New.Variety.Comparison.HasUniversalPoints`) for the restriction of G to the
category of elements of E. -/
lemma hasUniversalPoints_reprBy_elements (a : E.Elements) :
    HasUniversalPoints (Comparison.restrict (elementsProj E) G) (Y := reprBy a.fst) (Y' := reprBy a)
      { app _ := ↾fun f ↦ ⟨f.down.1⟩ } := by
  intro b y
  -- the universal point over `y : a.fst ⟶ b` is `y` itself, read as a map from `a` to the
  -- point `E.map y a.snd` over `b`; the coefficient map is the identity of `G b`
  refine ⟨E.elementsMk b (E.map y.down a.snd), ⟨⟨y.down, rfl⟩⟩, 𝟙 b, by aesop, ?_,
    bijective_map_id G b⟩
  rintro d ⟨z, hz⟩ f ⟨⟩
  -- the map `f : b ⟶ d.fst` respects the elements of `E`, as `y ≫ f` does; it gives the unique
  -- lift, as maps between elements are determined by their underlying maps
  have hf_el : E.map f (E.map y.down a.snd) = d.snd :=
    (E.map_comp_apply y.down f a.snd).symm.trans hz
  refine ⟨⟨f, hf_el⟩, ?_⟩
  aesop

/-- The tautological section (c, x) ↦ x of the pull-back of X to its own category of elements. -/
def tautologicalSection : onePointFunctor X.Elements ⟶ elementsProj X ⋙ X :=
  sectionMap ⟨fun a ↦ a.2, fun f ↦ f.2⟩

/-! ### Total cohomology over a slice -/

/-! ### Tests over a ring, coefficients, families of ideals, theories -/

/-! ### The theory of locally constant functions -/

end Theories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ChernClass
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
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

namespace New.Variety

/-!
## Kummer sequence, Tate module and its action on torsion coefficients

`New.Variety.TotalH N F` is total Ext(N, F), `New.Variety.TotalH.comp` the Yoneda product in diagram
order, and `New.Variety.abTensor` the pointwise tensor product over ℤ.
-/

/-!
## The projective line, the class η and the line formula

The projective line `New.Variety.projLine` sends a ring `B` to the points `(1 + u v : v)`. Along a
ring map the chosen rows change by units, and these units form a cocycle from `ℤ[ℙ¹]` to `𝔾_m`
(`New.Variety.projLine.cocycle`), the cocycle of `O(1)`. For a coefficient `M`, the product with `η`
at a point is `New.Variety.TorsionCoeff.etaAt`; the projective line formula
(`New.Variety.TorsionCoeff.HasLineFormula`) says that `1` and `η` are a basis over the cohomology of
every `S`.

Here `g : C ⥤ TestOver A` is a functor to tests over `A`, `New.Variety.ringOf g` gives the ring of
`g c`, `New.Variety.freeAb` is `Y ↦ ℤ[Y]`, and `New.Variety.H N F n` is `Extⁿ(N, F)` of functors
`C ⥤ Ab`.
-/

section LineChernClass

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.New.Variety.TotalH _root_.FreeAbelianGroup _root_.GRHReadable.Ideal _root_.Ideal

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _}
  [Category C]
  [Category C']
  {ℓ : ℕ}
  {A : Type}
  [CommRing A]

/-! ### The projective line and the cocycle of `O(1)` -/

/-- The relation on pairs `(u, v)` whose classes are the points of the projective line. The pair
`(u, v)` stands for the row `(1 + u v, v)`; two pairs are related if the determinant of their rows
is zero. This gives the points `(a : v)` with a representative such that `a ≡ 1 mod v`. -/
def projLineSetoid (B : Type) [CommRing.{0} B] : Setoid (B × B) where
  r (x y : B × B) := (1 + x.1 * x.2) * y.2 = x.2 * (1 + y.1 * y.2)
  iseqv := by grind [Equivalence.mk]

/-- The projective line as a functor (`PointFunctor`) from commutative rings (`CommRingCat`) to
`Type 1`: B goes to the set of points (1 + uv : v) with u, v in B, that is, pairs (u, v) modulo
`New.Variety.projLineSetoid`. -/
def projLine : PointFunctor where
  obj B := ULift (Quotient (projLineSetoid B))
  map f :=
    ↾fun q ↦ ⟨q.1.map (Prod.map f.hom f.hom) fun x y
      (h : (1 + x.1 * x.2) * y.2 = x.2 * (1 + y.1 * y.2)) ↦
        show (1 + f.hom x.1 * f.hom x.2) * f.hom y.2 = f.hom x.2 * (1 + f.hom y.1 * f.hom y.2) by
          simpa using congrArg f.hom h⟩
  map_id _ := by
    ext ⟨⟨⟩⟩
    rfl
  map_comp _ _ := by
    ext ⟨⟨⟩⟩
    rfl

/-- The product of copies of the projective line indexed by `ι`. -/
def projLinePow (ι : Type) : PointFunctor where
  obj B := ι → projLine B
  map f := ↾fun q i ↦ projLine.map f (q i)

namespace projLine

variable {B B' : CommRingCat} (f : B ⟶ B') (q : projLine B)

/-- The homogeneous coordinates `(1 + u v, v)` of a point, for a chosen representative `(u, v)`. -/
def unimodularRow : B × B := (1 + q.down.out.1 * q.down.out.2, q.down.out.2)

/-- The row `(1 + u v, v)` of a pair `x = (u, v)` is a unit times the row of its point. -/
lemma exists_unit_smul_unimodularRow (x : B × B) :
    ∃ ε : Bˣ, (1 + x.fst * x.snd, x.snd) = ε.val • unimodularRow ⟨⟦x⟧⟩ := by
  -- The chosen representative `y` of the class of `x` has a row of determinant zero with that of
  -- `x`. Writing `x = (u, v)` and `y = (u', v')`, the unit is `1 + (u - u') v`, with inverse
  -- `1 + (u' - u) v'`.
  let y : B × B := (⟦x⟧ : Quotient (projLineSetoid B)).out
  have h_det : (1 + y.fst * y.snd) * x.snd = y.snd * (1 + x.fst * x.snd) :=
    Quotient.mk_out (s := projLineSetoid B) x
  have h_mul_inv : (1 + (x.fst - y.fst) * x.snd) * (1 + (y.fst - x.fst) * y.snd) = 1 := by
    linear_combination (x.fst - y.fst) * h_det
  have h_fst : 1 + x.fst * x.snd = (1 + (x.fst - y.fst) * x.snd) * (1 + y.fst * y.snd) := by
    linear_combination y.fst * h_det
  have h_snd : x.snd = (1 + (x.fst - y.fst) * x.snd) * y.snd := by
    linear_combination h_det
  have h_row : unimodularRow (⟨⟦x⟧⟩ : projLine B) = (1 + y.fst * y.snd, y.snd) := rfl
  refine ⟨Units.mkOfMulEqOne _ _ h_mul_inv, ?_⟩
  simp [h_row, ← h_fst, ← h_snd]

/-- Unit multiples of chosen rows determine both the unit and the point. -/
lemma eq_and_eq_of_smul_unimodularRow_eq {q q' : projLine.obj B} {a b : Bˣ}
    (h_smul : a.val • unimodularRow (B := B) q = b.val • unimodularRow q') :
    a = b ∧ q = q' := by
  -- Compare the coordinates of the rows of the chosen representatives of `q` and `q'`.
  obtain ⟨h_fst, h_snd⟩ :
      a.val * (1 + q.down.out.fst * q.down.out.snd) =
          b.val * (1 + q'.down.out.fst * q'.down.out.snd) ∧
        a.val * q.down.out.snd = b.val * q'.down.out.snd := by
    simpa only [unimodularRow, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] using h_smul
  -- Cross-multiplying the two coordinates gives `a` times the relation that defines the line.
  have h_rel : (1 + q.down.out.fst * q.down.out.snd) * q'.down.out.snd =
      q.down.out.snd * (1 + q'.down.out.fst * q'.down.out.snd) := by
    apply a.mul_right_inj.mp
    linear_combination q'.down.out.snd * h_fst - (1 + q'.down.out.fst * q'.down.out.snd) * h_snd
  obtain rfl : q = q' := ULift.down_injective (Quotient.out_equiv_out.mp h_rel)
  -- The coordinates `1 + u v` and `v` of the row of a representative `(u, v)` generate the unit
  -- ideal, so `a = b`.
  exact ⟨Units.ext (by linear_combination h_fst - q.down.out.fst * h_snd), rfl⟩

/-- The image under `f` of a point `q` is the class of the image of its chosen representative. -/
lemma map_eq_mk_map_out (f : B ⟶ B') (q : projLine B) :
    projLine.map f q = ⟨⟦q.down.out.map f f⟧⟩ := by
  exact congrArg (projLine.map f) (congrArg ULift.up q.down.out_eq.symm : q = ⟨⟦q.down.out⟧⟩)

end projLine

open _root_.GRHReadable.New.Variety.projLine

/-! ### The class `η` -/

/-! ### The product with `η` on a coefficient, and the line formula -/

end LineChernClass

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

variable (n)

variable [Fintype m] (z : Matrix m σ R) {R' : Type _} [CommRing R'] [Fintype σ] [DecidableEq σ]

/-! ### Linear substitutions, symmetric powers and polynomials from coefficients -/

attribute [local simp] _root_.GRHReadable.New.fockPairing
attribute [local simp↓ low] _root_.GRHReadable.New.jet_eq_sum
attribute [local simp↓] _root_.GRHReadable.New.jet_mul_X
/-- For an `m × σ` matrix `z` over the commutative ring `R`, the substitutions by `z` and by `zᵀ`
(`New.linSubst`) are adjoint for the Fock form `⟨p, q⟩ = p(∂) q (0)`. -/
lemma fockPairing_linSubst {σ m R : Type} [CommRing R] [Fintype m] (z : Matrix m σ R) [Fintype σ]
    [DecidableEq σ] (f : MvPolynomial m R) (g : MvPolynomial σ R) :
    fockPairing R f (linSubst z g) = fockPairing R (linSubst zᵀ f) g := by
  classical
  -- A factor `X i` of `f` moves across the Fock form as `pderiv i` (`fockPairing_mul_X`), and
  -- both sides then agree by the chain rule; for constants only the constant terms matter.
  induction f using MvPolynomial.induction_on generalizing g with
  | C c => simp [linSubst, fockPairing_C, hom_bind₁, -fockPairing]
  | add p q hp hq => simp [hp, hq, -fockPairing]
  | mul_X p i hp =>
    have h_subst : linSubst zᵀ (p * X i) = ∑ a : σ, z i a • (linSubst zᵀ p * X a) := by
      simp [linSubst, univ.mul_sum]
    simp [fockPairing_mul_X, pderiv_linSubst, h_subst, hp, -fockPairing]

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
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

variable [DecidableEq Φ]

/-! ### Characterisation of Schur matrices and diagonal matrices -/

/-! ### Base change and multiplicativity -/

/-- Entrywise form of `New.schur_map`: φ applied to an entry of S_κ(z) is the same entry of the
Schur matrix of the matrices with entries φ(z_τ(a, b)). -/
lemma map_schur (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    [FunLike F R S] [RingHomClass F R S] (φ : F) (i : WeylIndexFamily n' κ)
      (j : WeylIndexFamily n κ) :
    φ (schur κ z i j) = schur κ (fun τ : Φ ↦ of fun (a : n' τ) (b : n τ) ↦ φ (z τ a b)) i j := by
  rw [← Matrix.map_apply (f := φ), ← schur_map h_fits z φ]
  rfl

attribute [local simp] _root_.GRHReadable.New.schur_diagonal_eq_prod
/-- Assume `FitsRanks n n' κ`: at every place τ, |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for
|n_τ| < h < |n'_τ|. Let S_κ(z) = `schur κ z` be the matrix whose row i holds the coordinates of
b'_i(z y) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}, where b and b' are `nablaBasis` for n and n', and
d_τ = `schurDetExp n n' κ τ` is κ_τ(|n_τ|) if |n_τ| < |n'_τ| and 0 otherwise. Then S_κ(z g) = ∏_τ
det(g_τ)^{d_τ} · S_κ(z) S_κ(g) for z_τ of size n'_τ × n_τ and square g_τ of size n_τ over R. -/
lemma schur_mul_right (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    schur κ (fun τ : Φ ↦ z τ * g τ) =
      (∏ τ : Φ, (g τ).det ^ schurDetExp n n' κ τ) • (schur κ z * schur κ g) := by
  -- Substitute `z`, then `g`, and expand both times by `sum_schur_smul_nablaBasis`; `g` multiplies
  -- the power of the determinants in the first expansion by the scalar (`rowSubst_detPow`).
  refine schur_eq_of_expansion fun i ↦ ?_
  calc ∑ j : WeylIndexFamily n κ, ((∏ τ : Φ, (g τ).det ^ schurDetExp n n' κ τ) •
          (schur κ z * schur κ g)) i j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ))
      = ∑ k : WeylIndexFamily n κ, schur κ z i k •
          rowSubst g (nablaBasis R n κ k * detPow R n (schurDetExp n n' κ)) := by
        simpa [mul_sum, mul_left_comm, Matrix.mul_apply, sum_smul, sum_mul, smul_sum,
          ← mul_smul] using sum_comm
    _ = rowSubst g (rowSubst z (nablaBasis R n' κ i)) := by
        simp only [← sum_schur_smul_nablaBasis h_fits z i, map_sum, map_smul]
    _ = rowSubst (fun τ : Φ ↦ z τ * g τ) (nablaBasis R n' κ i) := rowSubst_rowSubst ..

/-- If the sizes fit κ, scaling z_τ by t_τ scales S_κ(z) by the product of the t_τ^{|κ_τ|}, where
|κ_τ| = Σ_{h < |n'_τ|} h κ_τ(h) is the number of boxes at τ. -/
lemma schur_smul (h_fits : FitsRanks n n' κ) (t : Φ → R) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) :
    (schur κ fun τ : Φ ↦ t τ • z τ) =
      (∏ τ : Φ, t τ ^ ∑ i ∈ range (rankAt n' τ), i * κ τ i) • schur κ z := by
  -- A scalar is a diagonal matrix, whose Schur matrix is again a scalar.
  simp [smul_eq_diagonal_mul, schur_mul_left h_fits, sum_range, ← pow_mul, ← prod_pow_eq_pow_sum]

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
-- module Solutions.GRHReadable.Lib.General.Measure.HaarNormalisation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

variable {V : Type} {W : Type} [MeasureSpace V] [MeasureSpace W]
  {q : V → ℝ} {q' : W → ℝ} {a b : ℝ} {ι : Type} [Fintype ι]
  [SigmaFinite (volume : Measure V)] [SFinite (volume : Measure W)]

/-- Let the volume on `V` be σ-finite with `∫ exp (-t q) = (π / t) ^ a` for all `t > 0`, and let
`q ≥ 0` be measurable. For `c > 0`, `s > 0` and `a < s`, the lower integral of `(c + q) ^ (-s)` is
`π ^ a c ^ (a - s) Γ(s - a) / Γ(s)`. -/
lemma lintegral_inv_add_rpow [h : HasGaussianIntegral a q] {s c : ℝ} (hc : 0 < c) (ha : a < s)
    (hq_nonneg : ∀ x : V, 0 ≤ q x) (hs : 0 < s) (hq : Measurable q := by fun_prop) :
    ∫⁻ x : V, ENNReal.ofReal ((c + q x)⁻¹ ^ s) =
      ENNReal.ofReal (π ^ a / Gamma s * ((1 / c) ^ (s - a) * Gamma (s - a))) := by
  -- Write `(c + q x)⁻¹ ^ s` as the Gamma integral `Γ(s)⁻¹ ∫ t ^ (s - 1) exp (-(c + q x) t) dt`,
  -- swap the integrals, integrate in `x` by `HasGaussianIntegral.integral_exp_eq`, and read the
  -- result as a Gamma integral.
  let F (x : V) (t : ℝ) : ℝ := (Gamma s)⁻¹ * (t ^ (s - 1) * rexp (-((c + q x) * t)))
  have h_point (x : V) :
      ENNReal.ofReal ((c + q x)⁻¹ ^ s) = ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (F x t) := by
    have h_pos : 0 < c + q x := add_pos_of_pos_of_nonneg hc (hq_nonneg x)
    have h_cancel : (c + q x)⁻¹ ^ s = (Gamma s)⁻¹ * ((1 / (c + q x)) ^ s * Gamma s) := by
      field_simp
    rw [h_cancel, lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi hs h_pos (by positivity)]
  have h_slice (t : ℝ) (ht : 0 < t) : ∫⁻ x : V, ENNReal.ofReal (F x t) =
      ENNReal.ofReal (π ^ a / Gamma s * (t ^ (s - a - 1) * rexp (-(c * t)))) := by
    refine lintegral_ofReal_eq_of_integral_eq ?_ (by positivity)
      (.of_forall fun x ↦ show 0 ≤ F x t by positivity)
    have h_split (x : V) :
        F x t = (Gamma s)⁻¹ * t ^ (s - 1) * rexp (-(c * t)) * rexp (-t * q x) := by
      simp only [F, mul_assoc, ← exp_add]
      ring_nf
    calc ∫ x : V, F x t
      _ = (Gamma s)⁻¹ * t ^ (s - 1) * rexp (-(c * t)) * (π / t) ^ a := by
        simp only [h_split, integral_const_mul, h.integral_exp_eq ht]
      _ = π ^ a / Gamma s * (t ^ (s - a - 1) * rexp (-(c * t))) := by
        rw [div_rpow pi_pos.le ht.le, sub_right_comm, rpow_sub ht (s - 1) a]
        ring
  rw [lintegral_congr h_point, lintegral_lintegral_swap (by fun_prop),
    setLIntegral_congr_fun measurableSet_Ioi h_slice,
    lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi (sub_pos.2 ha) hc (by positivity)]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.HolomorphicIntegrals
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-!
## Analytic maps into C(K, ℂ) and analyticity of differentiable maps

The idea is Cauchy's formula in one coordinate at a time, the circle being adjoined to K.
The strong integral `New.strongIntegral` serves here as the functional f ↦ ∫ f dμ on C(K, ℂ)
(`New.strongIntegral_eval`).
-/

/-! ## The Schwarz lemma, holomorphic parameter integrals, Mellin integrals -/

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

section HuaIntegral

open _root_.ComplexOrder _root_.Fintype _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.MatrixOrder _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Real

/-- Euler's beta integral: for Im z > 0 and s > 1/2, the integral over real t of |z + t|^{−2s}
equals √π Γ(s − 1/2)/Γ(s) · (Im z)^{−(2s−1)}. -/
lemma New.lintegral_norm_add_rpow (z : ℂ) {s : ℝ} (hz : 0 < z.im) (hs : 1 / 2 < s) :
    ∫⁻ t : ℝ, ENNReal.ofReal (‖z + t‖ ^ (-2 * s)) =
      ENNReal.ofReal (√π * Gamma (s - 1 / 2) / Gamma s * z.im ^ (-(2 * s - 1))) := by
  -- After the shift by `z.re` the integrand is `(z.im ^ 2 + t ^ 2)⁻¹ ^ s`.
  have shift (t : ℝ) : ‖z + ↑(t - z.re)‖ ^ (-2 * s) = (z.im ^ 2 + t ^ 2)⁻¹ ^ s := by
    simp (disch := positivity) [rpow_neg, rpow_mul, Complex.norm_eq_sqrt_sq_add_sq, add_comm,
      inv_rpow]
  rw [← lintegral_sub_right_eq_self _ z.re]
  simp_rw [shift]
  rw [lintegral_inv_add_rpow (pow_pos hz 2) hs sq_nonneg (by bound)]
  have im_pow : (1 / z.im ^ 2) ^ (s - 1 / 2) = z.im ^ (-(2 * s - 1)) := by
    rw [one_div, inv_rpow (by positivity), ← rpow_natCast_mul hz.le, ← rpow_neg hz.le]
    norm_num [mul_sub]
  rw [← sqrt_eq_rpow π, im_pow]
  ring_nf

end HuaIntegral
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.ImaginaryQuadraticField
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny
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

attribute [local simp] _root_.GRHReadable.New.QuadField.sqrtNegD_sq
/-- For d ≡ 3 mod 4, the absolute value of the norm of x ∈ K ⊂ ℂ is |x|², as K has a single,
complex, infinite place. -/
lemma abs_norm_eq_norm_sq (x : QuadField d) : |(Algebra.norm ℚ x : ℝ)| = ‖(x : ℂ)‖ ^ 2 := by
  simpa [show (default : InfinitePlace (QuadField d)) x = ‖x.val‖ from rfl] using
    (prod_eq_abs_norm x).symm

/-- For `d ≡ 3 mod 4`, the absolute norm of the ideal generated by an integer `y` of `K = ℚ(√-d)`
is `y * ȳ`, where `star y = ȳ` is the complex conjugate of `y`. -/
lemma absNorm_span_eq_mul_star (y : 𝓞 (QuadField d)) :
    ((span {y}).absNorm : 𝓞 (QuadField d)) = y * star y := by
  -- The map to ℂ is injective, and both sides are `|y| ^ 2` there.
  have h_norm : ((span {y}).absNorm : ℝ) = ‖((y : QuadField d) : ℂ)‖ ^ 2 := by
    rw [← abs_norm_eq_norm_sq, ← coe_norm_int]
    simp [cast_abs]
  ext
  -- `cast_abs` is left out: it moves the absolute value on one side only
  simp [mul_conj', ← ofReal_pow, ← h_norm, -cast_abs]

/-! ### The ring of integers of `K` -/

/-- For `d ≡ 3 mod 4`, the element `betaK d = (1 + √-d) / 2` times its conjugate `1 - betaK d` is
the natural number `(d + 1) / 4`. The division is exact, as `4` divides `d + 1`. -/
lemma betaK_mul_one_sub : betaK d * (1 - betaK d) = (((d + 1) / 4 : ℕ) : 𝓞 (QuadField d)) := by
  suffices (1 + sqrtNegD d) / 2 * (1 - (1 + sqrtNegD d) / 2) = ((d : QuadField d) + 1) / 4 by
    simpa [RingOfIntegers.ext_iff]
  grind [sqrtNegD_sq]

/-- For d ≡ 3 mod 4, the element √−d = i√d of the ring of integers of K = ℚ(√−d), defined as
2·(1 + √−d)/2 − 1. -/
abbrev sqrtNegDInt : 𝓞 (QuadField d) := 2 * betaK d - 1

/-- For `d ≡ 3 mod 4`, the square of the algebraic integer `√-d = 2 * betaK d - 1` is `-d`. -/
lemma sqrtNegDInt_sq : sqrtNegDInt d ^ 2 = -d := by simp [two_mul, RingOfIntegers.ext_iff]

/-- For a prime `d ≡ 7` modulo `8`, the different ideal of the ring of integers of `K = ℚ(√-d)`
over `ℤ` is generated by `sqrtNegDInt d = 2 * betaK d - 1 = √-d`, and the subring `ℤ[betaK d]` is
the whole ring of integers of `K`, where `betaK d = (1 + √-d) / 2`. -/
lemma different_eq_span_and_adjoin_betaK [PrimeSevenModEight d] :
    differentIdeal ℤ (𝓞 (QuadField d)) = span {sqrtNegDInt d} ∧ ℤ[betaK d] = ⊤ := by
  -- `betaK d` is not rational (twice it has imaginary part `√d`), and `K` has degree `2`.
  have adjoin_eq_top : ℚ[(betaK d : QuadField d)] = ⊤ := by
    have : IsSimpleOrder (Subalgebra ℚ (QuadField d)) := isSimpleOrder_of_finrank (finrank_eq_two d)
    refine (eq_bot_or_eq_top _).resolve_left fun h_bot ↦ ?_
    obtain ⟨x, hx⟩ := Algebra.mem_bot.1 (h_bot.le (subset_adjoin (Set.mem_singleton _)))
    have h_double : algebraMap ℚ (QuadField d) (x + x) = 1 + sqrtNegD d := by simp [map_add, hx]
    have h_complex : (x : ℂ) + x = 1 + I * √d := by simpa using congrArg Subtype.val h_double
    simpa [NeZero.ne] using (congrArg Complex.im h_complex).symm
  -- `betaK d` is a root of `f = X ^ 2 - X + (d + 1) / 4`, and `f'(betaK d) = 2 * betaK d - 1 = √-d`
  -- divides the different, as its square is `-d` with `d` prime. As `betaK d` generates `K`, it
  -- follows that it generates the ring of integers (`differentIdeal_eq_span_of_dvd`).
  have h_mem : (d : 𝓞 (QuadField d)) ∈ span {sqrtNegDInt d} ^ 2 := by
    simp [span_singleton_pow, sqrtNegDInt_sq]
  let f : ℤ[X] := X ^ 2 - X + (((d + 1) / 4 : ℕ) : ℤ[X])
  have hf_root : aeval (betaK d) f = 0 := by
    simp only [f, map_add, map_sub, map_pow, aeval_X, map_natCast]
    linear_combination -betaK_mul_one_sub d
  have hf_derivative : aeval (betaK d) f.derivative = sqrtNegDInt d := by simp [f, map_ofNat]
  exact differentIdeal_eq_span_of_dvd ℚ adjoin_eq_top f hf_root hf_derivative
    (dvd_differentIdeal_of_mem_sq h_mem)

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

/-- Every rational prime `p` lies in some finite place of the number field `F`. -/
lemma exists_natCast_mem : ∃ w : FinPlace F, (p : 𝓞 F) ∈ w.asIdeal := by
  obtain ⟨P, hP, ⟨h_over⟩⟩ : Nonempty (primesOver (span {(p : ℤ)}) (𝓞 F)) :=
    nonempty_primesOver _
  -- A prime ideal over `(p)` is non-zero because `p ≠ 0`.
  exact ⟨⟨P, hP, fun h_bot ↦ by simp [h_bot, NeZero.ne] at h_over⟩, by simpa using h_over.le⟩

variable {F p} (w : FinPlace F)

/-- If the finite place `w` lies above the prime `p`, its absolute norm `w.q` is `p ^ f`, where
`f = w.asIdeal.inertiaDeg ℤ` is the residue degree of `w`. -/
lemma q_eq_pow_inertiaDeg (hw : (p : 𝓞 F) ∈ w.asIdeal) : w.q = p ^ w.asIdeal.inertiaDeg ℤ := by
  have : w.asIdeal.LiesOver (span {(p : ℤ)}) :=
    (liesOver_span_iff w.isPrime.ne_top (Nat.prime_iff_prime_int.1 hp.1)).2 (by simpa using hw)
  exact (pow_inertiaDeg p w.asIdeal).symm

/-- The residue degree is the order of Frobenius: if the finite place `w` lies above the prime `p`,
then `x ↦ x ^ p ^ n` is the identity modulo `w` exactly when the residue degree of `w` divides
`n`. -/
lemma inertiaDeg_dvd_iff_forall_pow_eq (hw : (p : 𝓞 F) ∈ w.asIdeal) (n : ℕ) :
    w.asIdeal.inertiaDeg ℤ ∣ n ↔
      ∀ x : 𝓞 F, Ideal.Quotient.mk w.asIdeal x ^ p ^ n = Ideal.Quotient.mk w.asIdeal x := by
  have : CharP (𝓞 F ⧸ w.asIdeal) p := w.charP_quotient hw
  -- The residue field has `p ^ f` elements, so `f` is its degree over `ZMod p`.
  have h_norm : w.q = p ^ Module.finrank (ZMod p) (𝓞 F ⧸ w.asIdeal) := by
    rw [pow_finrank_eq_natCard p, FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]
  have h_degree : w.asIdeal.inertiaDeg ℤ = Module.finrank (ZMod p) (𝓞 F ⧸ w.asIdeal) :=
    Nat.pow_right_injective hp.1.two_le ((w.q_eq_pow_inertiaDeg hw).symm.trans h_norm)
  calc
    w.asIdeal.inertiaDeg ℤ ∣ n ↔ frobeniusAlgHom (ZMod p) (𝓞 F ⧸ w.asIdeal) ^ n = 1 := by
      rw [h_degree, ← orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one]
    _ ↔ ∀ x : 𝓞 F, Ideal.Quotient.mk w.asIdeal x ^ p ^ n = Ideal.Quotient.mk w.asIdeal x := by
      simp [AlgHom.ext_iff, mk_surjective.forall, coe_frobeniusAlgHom]

/-- If the finite place `w` lies above the prime `p`, there is an `f` such that the absolute norm
`w.q` is `p ^ f` and `x ↦ x ^ p ^ n` is the identity modulo `w` exactly when `f ∣ n`. This `f` is
the residue degree of `w`. -/
lemma exists_q_eq_pow (hw : (p : 𝓞 F) ∈ w.asIdeal) :
    ∃ f : ℕ,
      w.q = p ^ f ∧
      ∀ n : ℕ,
        f ∣ n ↔
          ∀ x : 𝓞 F, Ideal.Quotient.mk w.asIdeal x ^ p ^ n = Ideal.Quotient.mk w.asIdeal x :=
  ⟨w.asIdeal.inertiaDeg ℤ, w.q_eq_pow_inertiaDeg hw, w.inertiaDeg_dvd_iff_forall_pow_eq hw⟩

end FinPlace

namespace QuadField

variable {d p} {R : Type*} [CommRing R] [CharP R p] [PrimeSevenModEight d]

/-! ### Frobenius on `√-d` -/

/-- For a prime `d ≡ 7 mod 8`, a ring map from the integers of `ℚ(√-d)` to a commutative ring sends
`√-d = 2 * betaK d - 1` to a square root of `-d`. -/
lemma map_sqrtNegDInt_sq (φ : 𝓞 (QuadField d) →+* R) : φ (sqrtNegDInt d) ^ 2 = -d := by
  rw [← map_pow, sqrtNegDInt_sq, map_neg, map_natCast]

/-- For a prime `d ≡ 7 mod 8`, the Legendre symbol `chiK d 2 = (2 / d)` is `1`. -/
lemma chiK_two {d : ℕ} [PrimeSevenModEight d] : chiK d 2 = 1 := by
  have h_mod : d % 8 = 7 := PrimeSevenModEight.mod_eight
  -- The second supplement to quadratic reciprocity: `(2 / d) = χ₈ d` for odd `d`.
  calc
    chiK d 2 = legendreSym d 2 := by simpa using chiK_eq_legendreSym d 2
    _ = χ₈ d := at_two (by omega)
    _ = 1 := by rw [χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega), ite_eq_left (.inr h_mod)]

/-- For a prime `d ≡ 7 mod 8`, an odd prime `p` and a square root `x` of `-d` in a ring `R` of
characteristic `p`, `x ^ (p - 1)` is the image in `R` of the Legendre symbol `(p / d)`. -/
lemma chiK_eq_pow_of_sq_eq_neg (hp_ne_two : p ≠ 2) {x : R} (hx : x ^ 2 = -d) :
    chiK d p = x ^ (p - 1) := by
  -- Quadratic reciprocity and Euler's criterion give `(-d) ^ (p / 2)`, which is `x ^ (p - 1)`.
  have hd_half : Odd (d / 2) := by grind [PrimeSevenModEight]
  have hp_half : p - 1 = 2 * (p / 2) := by grind [hp.1.odd_of_ne_two hp_ne_two]
  -- The sign `(-1) ^ (p / 2 * (d / 2))` is `(-1) ^ (p / 2)` because `d / 2` is odd.
  have h_recip : chiK d p = (-1) ^ (p / 2) * legendreSym p d := by
    simp [chiK_eq_legendreSym,
      quadratic_reciprocity' hp_ne_two (show d ≠ 2 by grind [PrimeSevenModEight]),
      neg_one_pow_eq_ite, Nat.even_mul, Nat.not_even_iff_odd.2 hd_half]
  have h_euler : (legendreSym p d : R) = d ^ (p / 2) := by
    simpa using congr_arg (castHom (dvd_refl p) R) (eq_pow p d)
  rw [hp_half, pow_mul, hx, neg_pow (d : R)]
  simp [h_recip, h_euler]

/-- For a prime `d ≡ 7 mod 8`, an odd prime `p` and a ring map `φ` from the integers of `ℚ(√-d)`
to a ring of characteristic `p`, the `n`-th power of Frobenius sends `φ (betaK d)` to the `x` with
`2 x - 1 = (p / d) ^ n φ (√-d)`. Here `betaK d = (1 + √-d) / 2`,
`sqrtNegDInt d = √-d = 2 * betaK d - 1` and `chiK d p` is the Legendre symbol `(p / d)`. -/
lemma eq_map_betaK_pow_iff (hp_ne_two : p ≠ 2) (φ : 𝓞 (QuadField d) →+* R) (n : ℕ) (x : R) :
    x = φ (betaK d) ^ p ^ n ↔ 2 * x - 1 = chiK d p ^ n * φ (sqrtNegDInt d) := by
  -- Frobenius multiplies the square root `φ (sqrtNegDInt d)` of `-d` by `chiK d p`.
  have h_frob : φ (sqrtNegDInt d) ^ p = chiK d p * φ (sqrtNegDInt d) := by
    rw [chiK_eq_pow_of_sq_eq_neg hp_ne_two (map_sqrtNegDInt_sq φ), pow_sub_one_mul hp.1.ne_zero]
  have h_iter : φ (sqrtNegDInt d) ^ p ^ n = chiK d p ^ n * φ (sqrtNegDInt d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        φ (sqrtNegDInt d) ^ p ^ (n + 1)
        _ = (chiK d p ^ n * φ (sqrtNegDInt d) : R) ^ p := by rw [pow_succ, pow_mul, ih]
        _ = frobenius R p (chiK d p ^ n) * φ (sqrtNegDInt d) ^ p := by rw [mul_pow, frobenius_def]
        _ = chiK d p ^ (n + 1) * φ (sqrtNegDInt d) := by
          rw [map_pow, map_intCast, h_frob, ← mul_assoc, ← pow_succ]
  -- Frobenius is a ring map, and `2` is a unit as `p` is odd.
  have h_add : φ (sqrtNegDInt d) ^ p ^ n = 2 * φ (betaK d) ^ p ^ n - 1 := by
    simp [← iterateFrobenius_def, map_ofNat]
  have h_unit : IsUnit (2 : R) := by
    simp [isUnit_ofNat_iff, p.prime_dvd_prime_iff_eq, Fact.out, hp_ne_two]
  rw [← h_iter, h_add, sub_left_inj, h_unit.mul_right_inj]

end QuadField

/-! ### The norm `q` and the values of the Legendre symbol -/

/-! ### Lifting the exponent at `2` -/

end New

end PrimesInK

/-! ## Decomposition of rational primes in K -/

section QuadFieldSplitting

open _root_.GRHReadable.Ideal _root_.Ideal _root_.IsDedekindDomain _root_.Ideal.IsDedekindDomain _root_.IsDedekindDomain.HeightOneSpectrum _root_.Quotient _root_.Ideal.Quotient
open scoped _root_.NumberField

namespace New.QuadField

variable {d p : ℕ} [Fact (d % 4 = 3)] [hp : Fact p.Prime] (w : FinPlace (QuadField d))

/-- Let `d` be a prime `≡ 7 mod 8` and `w` a prime of `K = ℚ(√-d)` above the rational prime `p`.
Then the absolute norm `w.q` of `w` is `p` if and only if the Legendre symbol
`chiK d p = (p / d)` is not `-1`. -/
lemma q_eq_iff_chiK_ne_neg_one (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) [PrimeSevenModEight d] :
    w.q = p ↔ chiK d p ≠ -1 := by
  have char_p : CharP (𝓞 (QuadField d) ⧸ w.asIdeal) p := w.charP_quotient hw
  set π : 𝓞 (QuadField d) →+* 𝓞 (QuadField d) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  -- `w.q = p ^ f`, and the residue degree `f` is the order of Frobenius on the residue field.
  have q_iff_frob : w.q = p ↔ ∀ x : 𝓞 (QuadField d), π x ^ p ^ 1 = π x := by
    rw [w.q_eq_pow_inertiaDeg hw, ← w.inertiaDeg_dvd_iff_forall_pow_eq hw 1]
    simp [hp.1.pow_eq_iff]
  -- Frobenius is a ring map and `betaK d` generates the ring of integers.
  have frob_iff :
      (∀ x : 𝓞 (QuadField d), π x ^ p ^ 1 = π x) ↔ π (betaK d) ^ p ^ 1 = π (betaK d) := by
    refine ⟨fun h_all ↦ h_all (betaK d), fun h_gen x ↦ ?_⟩
    have hx : x ∈ Algebra.adjoin ℤ {betaK d} := by
      simp [(different_eq_span_and_adjoin_betaK d).right]
    induction hx using Algebra.adjoin_induction with
    | mem y hy => rwa [Set.mem_singleton_iff.1 hy]
    | algebraMap r => simp [← frobenius_def]
    | add a b _ _ ha hb => rw [map_add, add_pow_char_pow, ha, hb]
    | mul a b _ _ ha hb => rw [map_mul, mul_pow, ha, hb]
  rw [q_iff_frob, frob_iff]
  obtain rfl | hp2 := eq_or_ne p 2
  · -- Both sides hold: `betaK d * (1 - betaK d) = (d + 1) / 4` is even, and `2` is a square mod
    -- `d`.
    have h_prod : π (betaK d) * (1 - π (betaK d)) = 0 := by
      rw [← map_one π, ← map_sub, ← map_mul, betaK_mul_one_sub, map_natCast,
        CharP.cast_eq_zero_iff _ 2]
      grind [PrimeSevenModEight]
    have h_fixed : π (betaK d) ^ 2 = π (betaK d) := by linear_combination -h_prod
    simp [h_fixed, chiK_two]
  · -- Frobenius multiplies `2 * betaK d - 1 = √-d` by the Legendre symbol, so it fixes `betaK d`
    -- iff the symbol is `1` in the residue field or `-d` vanishes there, that is `p = d`.
    have h_sqrt : 2 * π (betaK d) - 1 = π (sqrtNegDInt d) := by simp [map_ofNat]
    have h_fixed : π (betaK d) ^ p ^ 1 = π (betaK d) ↔
        (chiK d p : _ ⧸ w.asIdeal) = 1 ∨ π (sqrtNegDInt d) = 0 := by
      rw [eq_comm, eq_map_betaK_pow_iff hp2 π, h_sqrt, eq_comm, mul_left_eq_self₀, pow_one]
    have h_ramified : π (sqrtNegDInt d) = 0 ↔ p = d := by
      rw [← sq_eq_zero_iff, map_sqrtNegDInt_sq π, neg_eq_zero, CharP.cast_eq_zero_iff _ p,
        Nat.prime_dvd_prime_iff_eq hp.1 Fact.out]
    have h_neg : (-1 : 𝓞 (QuadField d) ⧸ w.asIdeal) ≠ 1 :=
      Ring.neg_one_ne_one_of_char_ne_two (by rwa [ringChar.eq _ p])
    rw [h_fixed, h_ramified]
    obtain ⟨h_eq, h_symbol⟩ | ⟨h_ne, h_symbol | h_symbol⟩ := chiK_cases d p
    · rw [h_symbol]
      simp [h_eq]
    · simp [h_symbol]
    · simp [h_ne, h_symbol, h_neg]

/-- Let `d ≡ 3 mod 4` and let `w` be a place of `K = ℚ(√-d)` over the prime `p`. Write `u.q` for
the absolute norm of a place `u`. Either `p` is inert, that is, `(p) = w` and `w` has norm `p ^ 2`,
or `(p) = w J` for a place `J`, and `w` and `J` both have norm `p` (here `J = w` is allowed: the
ramified case). -/
lemma span_eq_or_exists_span_eq_mul (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) :
    (span {(p : 𝓞 (QuadField d))} = w.asIdeal ∧ w.q = p ^ 2) ∨
      ∃ J : FinPlace (QuadField d),
        span {(p : 𝓞 (QuadField d))} = w.asIdeal * J.asIdeal ∧ w.q = p ∧ J.q = p := by
  -- Write `(p) = w * J` and take norms: `p ^ 2 = N w * N J` with `N w ≠ 1`.
  obtain ⟨J, hJ : span {(p : 𝓞 (QuadField d))} = w.asIdeal * J⟩ := dvd_span_singleton.2 hw
  have norm_mul : absNorm w.asIdeal * absNorm J = p ^ 2 := by
    simpa [hJ, ← Nat.cast_mul, sq] using absNorm_span_eq_mul_star d p
  obtain rfl | hJ_top := eq_or_ne J ⊤
  · -- `p` is inert: `(p) = w` and `N w = p ^ 2`.
    exact .inl ⟨by simpa using hJ, by simpa using norm_mul⟩
  · -- Both norms are `p`, so `J` is prime.
    obtain ⟨norm_w, norm_J⟩ : absNorm w.asIdeal = p ∧ absNorm J = p := by
      simpa [hJ_top, hp.1.mul_eq_prime_sq_iff, w.isPrime.ne_top] using norm_mul
    have norm_irreducible : Irreducible (absNorm J) := by
      simpa [norm_J, Nat.irreducible_iff_prime, Nat.prime_iff] using hp.1
    have J_prime : Prime J := (irreducible_of_irreducible_absNorm norm_irreducible).prime
    exact .inr ⟨ofPrime J_prime, hJ, norm_w, norm_J⟩

/-- Let `d ≡ 3 mod 4` and let `w` be a place of `K = ℚ(√-d)` over the prime `p`. Write `u.q` for
the absolute norm of a place `u`. There is a place `J` such that
(a) the places over `p` are exactly `w` and `J`;
(b) either `J = w` has norm `p ^ 2` (the inert case), or `w` and `J` both have norm `p` and
`(p) = w J` (here `J = w` is allowed: the ramified case). -/
lemma prime_inert_or_eq_mul (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) :
    ∃ J : FinPlace (QuadField d),
      (∀ u : FinPlace (QuadField d), (p : 𝓞 (QuadField d)) ∈ u.asIdeal ↔ u = w ∨ u = J) ∧
      (w = J ∧ w.q = p ^ 2 ∨
        w.q = p ∧ J.q = p ∧ span {(p : 𝓞 (QuadField d))} = w.asIdeal * J.asIdeal) := by
  obtain ⟨h_span, norm_w⟩ | ⟨J, h_span, norm_w, norm_J⟩ := span_eq_or_exists_span_eq_mul w hw
  · refine ⟨w, fun u ↦ ?_, .inl ⟨rfl, norm_w⟩⟩
    rw [w.mem_asIdeal_iff_of_span_eq h_span, or_self]
  · exact ⟨J, w.mem_asIdeal_iff_of_span_eq_mul h_span, .inr ⟨norm_w, norm_J, h_span⟩⟩

end New.QuadField

end QuadFieldSplitting

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Completion
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.map_map_structureMap _root_.GRHReadable.New.Variety.structureMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Variety.CoeffAction end GRHReadable.New.Variety.CoeffAction
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Derived completeness, adic approximation of comparisons and completed base change

This file shows that comparison maps of cohomology are bijective, by reduction modulo a scalar and
successive approximation. `New.Variety.H N F n` is `Extⁿ(N, F)` in the category `AbFunctor C` of
functors `C ⥤ Ab`. `New.Variety.moduleCoeff Φ` is a module-valued functor `Φ` (`act a` is
multiplication by `a` on it, `push N q n` is the map on `Hⁿ` induced by `q`, and `a • x` on `Hⁿ` is
`push N (act a) n x`), read as such a functor of coefficients.

## Main definitions and results

* `New.Variety.IsDerivedComplete`: derived π-completeness, the bijectivity of `New.shiftDiff π` on
  sequences. It passes to powers `ι → X`, to retracts up to a power of π, to cohomology
  (`New.Variety.IsDerivedComplete.cohomology`) and, in finite rank, to base change
  (`New.Variety.IsDerivedComplete.baseChange`).
* `New.Variety.Comparison.IsBijective.of_mod`: a comparison of complete cohomology groups that is
  bijective modulo `a` is bijective.
* `New.Variety.IsCompletionBijective`, `New.Variety.moduleCompletionIso`: linear maps that are
  bijective on p-adic completions, and the p-adic completion of an algebra, as a module.
* `New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`: `Hⁿ(N, S ⊗ Θ) → Hⁿ(N, X)` is
  bijective if `S ⊗ Θ → X` is so modulo p. The cohomology of `N` must commute with flat base change.
  `W` must be a discrete valuation ring with uniformiser p, and `S` must be flat over `W`. The lemma
  also needs completeness and no p-torsion of `W`, `S` and every value of `Θ` and `X`, and finite
  rank of `Hⁿ(N, Θ)` for each n where the kernel of the map on `Hⁿ` is p-divisible.

Notions from other files:
* `New.shiftDiff`: The operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in a module.
* `New.Variety.Comparison.IsBijective`: For a functor φ: C' → C, a map β: F∘φ → F' and α: N' → N∘φ,
  the map Ext^n(N, F) → Ext^n(N', F') is bijective for every n.
* `New.Variety.IsReductionMod`: The map f is surjective, and f(x) = 0 exactly when x is a multiple
  m·y of m.
* `New.Variety.HasFlatBaseChange`: a functor N to abelian groups has it if M ⊗_S Hⁿ(N, Φ) → Hⁿ(N, M
  ⊗_S Φ) is bijective for all n, all functors Φ to S-modules and all S-flat M.
* `New.Variety.Comparison.restrict`: The cohomological comparison datum along a functor φ: C' → C
  from an abelian-group-valued functor N to N∘φ, with identity coefficient map.

## Relation to the literature

Known result: Derived completeness for a principal ideal, covering Nakayama, finiteness and
completed base change. Only modules and Ext groups are treated, and completeness is defined as
bijectivity of x_n - a x_(n+1) on sequences. Base change is proved for modules of finite rank over a
discrete valuation ring, with bounded torsion shown by hand. Source: Stacks Project 091N, 091P,
0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L. Positselski,
Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.
-/

noncomputable section

section Completion

namespace New.Variety

open _root_.GRHReadable.New.Variety.CoeffAction _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ModuleCat _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.New.Variety.H _root_.GRHReadable.Finset _root_.Finset _root_.Fact

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S]
  {N G : AbFunctor C} {N' G' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S}
  {Φ' : C' ⥤ ModuleCat S} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶ G} {p : ℕ}
  {B : Type _} [CommRing B] [Algebra S B] {W : Type _} [CommRing W] {π : W}
  {X E Y F : Type*} [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E]
  [AddCommGroup Y]

/-! ### Derived completeness -/

/-! ### Reduction modulo a scalar and the adic step -/

/-! ### p-adic completion of algebras and modules -/

open _root_.AdicCompletion _root_.GRHReadable.New.Adic _root_.Submodule.Quotient _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.GRHReadable.New.Variety.Comparison _root_.LinearEquiv

variable (S p)

/-- The natural transformation from the identity functor on commutative S-algebras to the p-adic
completion functor, given by the canonical map from B to its completion. -/
def algCompletion.of : 𝟭 (CommAlg S) ⟶ algCompletion S p where
  app B := CommAlgCat.ofHom (toAlgHom S B (PrincipalCompletion B p))
  naturality := by
    delta algCompletion
    aesop

end New.Variety

end Completion

/-! ## Comparisons with identity coefficient map as restrictions -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.DimensionFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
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

/-!
## Multiples of a positive type have no base point

Throughout, `L` is a full lattice in a finite-dimensional complex space `V`, and `(B, χ)` are
Appell–Humbert data for `L` (`New.IsAppellHumbert`) whose Riemann form is positive
(`New.IsPosRiemann`).
-/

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

namespace New

open _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.ThetaTori

variable {V V' ι : Type} [FinComplexSpace V] [FinComplexSpace V']
  (B : RealComplexForm V) (b : V →L[ℂ] V) {L : Submodule ℤ V}

/-- For the sum of the pull-backs of forms B_i along linear maps A_i, the twisted translate by u of
the product of the f_i∘A_i is the product of the pulled-back translates of f_i by A_i u. -/
lemma thetaShift_prod [Fintype ι] {B : ι → RealComplexForm V} {A : ι → V' →L[ℂ] V} {f : ι → V → ℂ}
    (u : V') :
    thetaShift (∑ i : ι, pullForm (A i) (B i)) u (∏ i : ι, f i ∘ A i) =
      ∏ i : ι, thetaShift (B i) (A i u) (f i) ∘ A i := by
  simp [funext_iff, thetaShift_apply, sum_div, exp_add, exp_neg, exp_sum, prod_mul_distrib]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.FieldsAndPlaces
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

/-! ### The fields `K` and `E` -/

/-- The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. -/
abbrev K : IntermediateField ℚ ℂ := QuadField P.d

/-- The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order q₁ = 3^c
2^s q₀. -/
def E : Type := CyclotomicField (P.q₁ s) P.K
  deriving Field, Algebra P.K, NumberField

/-- The infinite places of the field E = K(ζ) at level s; they carry the group structure of
Gal(E/K) (`New.Parameters.galOfPlace`). -/
protected abbrev Φ : Type := InfinitePlace (P.E s)

instance instIsCyclotomicExtensionSingletonNatSetQ₁SubtypeComplexMemIntermediateFieldRatKE : IsCyclotomicExtension {P.q₁ s} P.K (P.E s) := CyclotomicField.isCyclotomicExtension ..

instance instIsTotallyComplexE : IsTotallyComplex (P.E s) := isTotallyComplex_of_algebra P.K _

/-! ### The infinite places of `E` as a group -/

/-- Two `K`-embeddings of `E` in `ℂ` that induce the same infinite place are equal. -/
lemma algHom_eq_of_mk_eq {φ ψ : P.E s →ₐ[P.K] ℂ}
    (h_mk : InfinitePlace.mk φ.toRingHom = InfinitePlace.mk ψ.toRingHom) : φ = ψ := by
  obtain h_eq | h_conj := mk_eq_iff.1 h_mk
  · exact AlgHom.coe_ringHom_injective h_eq
  · -- Restricted to `K`, this says that the embedding of the imaginary field `K` is real.
    have h_real : ComplexEmbedding.IsReal (algebraMap P.K ℂ) := RingHom.ext fun x ↦ by
      simpa using RingHom.congr_fun h_conj (algebraMap P.K (P.E s) x)
    exact absurd h_real (IsTotallyComplex.complexEmbedding_not_isReal _)

/-- A chosen primitive q₁-th root of unity ζ in E. -/
def ζ : P.E s := zeta (P.q₁ s) P.K (P.E s)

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
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.InvariantAverage
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- The linear substitutions (`linSubst`) of the variables `σ` by a matrix `A` and by `Aᵀ` have
matrices in the monomial basis that are transposes of each other up to the factors
`α! = ∏ i, (α i)!`. This is their adjointness for `fockPairing`, the bilinear form with
`⟨x ^ α, x ^ α⟩ = α!`, written out for two monomials. -/
lemma prod_factorial_mul_coeff_linSubst {O σ : Type} [CommRing O] [Fintype σ] (A : Matrix σ σ O)
    (α β : σ →₀ ℕ) :
    (∏ i : σ, (α i)! : ℕ) * (linSubst A (monomial β 1)).coeff α =
      (∏ i : σ, (β i)! : ℕ) * (linSubst Aᵀ (monomial α 1)).coeff β := by
  classical
  have h_pairing (γ : σ →₀ ℕ) (g : MvPolynomial σ O) :
      fockPairing O (monomial γ 1) g = (∏ i : σ, (γ i)! : ℕ) * g.coeff γ := by
    simp [fockPairing_monomial, prod_fintype]
  rw [← h_pairing, ← h_pairing, fockPairing_linSubst, fockPairing_comm]

/-- Let `O` be a valuation domain of characteristic `0` in which the prime `p` is not a unit. There
are weights `η γ ∈ O` of the monomials in the variables `σ`, with
`p ^ (#σ * f) = multinomial γ * η γ` in degree `< p ^ f`, such that the symmetric bilinear form with
the diagonal values `η γ` is invariant in the sense that linear substitutions by a matrix and by its
transpose are adjoint for it (`IsAdjointWeight`). -/
lemma exists_isAdjointWeight {O : Type} (σ : Type) [CommRing O] [Fintype σ] [IsDomain O]
    [CharZero O] [ValuationRing O] {p : ℕ} (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) (f : ℕ) :
    ∃ η : (σ →₀ ℕ) → O,
      (∀ γ : σ →₀ ℕ, γ.degree < p ^ f → (p : O) ^ (Fintype.card σ * f) = γ.multinomial * η γ) ∧
      IsAdjointWeight η := by
  classical
  -- `η γ` is `p ^ (card σ * f)` over the multinomial coefficient in degree `< p ^ f`, else `0`.
  have h_quot (γ : σ → ℕ) : ∃ c : O,
      (if ∑ i, γ i < p ^ f then (p : O) ^ (card σ * f) else 0) = multinomial univ γ * c := by
    split_ifs with h_lt
    exacts [cast_multinomial_dvd_pow hp_prime hp univ γ h_lt, dvd_zero _]
  choose (η : (σ → ℕ) → O) hη using h_quot
  refine ⟨fun γ ↦ η γ, fun γ hγ ↦ ?_, fun A α β ↦ ?_⟩
  · rw [multinomial_eq_of_support_subset (subset_univ _), ← hη γ, ← degree_eq_sum, ite_eq_left hγ]
  by_cases h_deg : ∑ i, α i = ∑ i, β i
  · -- Multiply by the factorial of the common degree and use adjointness for the weights `α!`.
    refine mul_left_cancel₀ (cast_ne_zero.2 (∑ i, α i).factorial_ne_zero) ?_
    calc ((∑ i, α i)! : O) * ((linSubst A (monomial β 1)).coeff α * η α)
        = (∏ i, (α i)! : ℕ) * (linSubst A (monomial β 1)).coeff α * (multinomial univ α * η α) := by
          rw [← multinomial_spec univ α, cast_mul]; ring
      _ = (∏ i, (β i)! : ℕ) * (linSubst Aᵀ (monomial α 1)).coeff β *
            (multinomial univ β * η β) := by
          rw [prod_factorial_mul_coeff_linSubst, ← hη α, ← hη β, h_deg]
      _ = (∑ i, α i)! * (η β * (linSubst Aᵀ (monomial α 1)).coeff β) := by
          rw [h_deg, ← multinomial_spec univ β, cast_mul]; ring
  · -- In different degrees both coefficients vanish.
    simp [coeff_linSubst_monomial_eq_zero, h_deg, Ne.symm h_deg]

/-! ### Conjugation and averages -/

/-- Let `O` be a valuation domain of characteristic `0` in which the prime `p` is not a unit, let
`ι : W → O` be a ring map from a local ring whose residue field is finite with at least `D + k`
elements, and let `D < p ^ f`. The matrices `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j` act
on polynomials in the entries of a `k × k` matrix `X` by the conjugation `X ↦ ι(a⁻¹) * X * ι(a)`.
For all weights `ρ` of the indices and every threshold `t` there is a linear form `I` on these
polynomials that is invariant under conjugation, vanishes on the monomials `α` of row weight
`∑ α (i, j) • ρ i > t`, and agrees modulo an ideal `J` with `p ^ (k² f) ψ(1)` on every `ψ` of degree
at most `D` whose conjugates have the coefficients of such monomials in `J` (`IsAverage`). -/
theorem exists_isAverage {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) [IsDomain O] [CharZero O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) (f : ℕ) {D : ℕ} (hD : D < p ^ f)
    (hW : D + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ) (t : ℤ) :
    ∃ I : Dual O (MvPolynomial (Fin k × Fin k) O),
      IsAverage τ ι ρ t ((p : O) ^ (k ^ 2 * f)) D I := by
  -- `I` is the sum of the parts of degree `d ≤ D`, for the weights
  -- `η γ = p ^ (k² f) / multinomial γ`.
  obtain ⟨η, hη_mul, hη_adj : IsAdjointWeight η⟩ :=
    exists_isAdjointWeight (Fin k × Fin k) hp_prime hp f
  have h_const (α : Fin k × Fin k →₀ ℕ) (hα : degree α ≤ D) :
      (p : O) ^ (k ^ 2 * f) = α.multinomial * η α := by
    simpa [sq] using hη_mul α (hα.trans_lt hD)
  have h_card (d : Fin (D + 1)) : d + k ≤ Nat.card (ResidueField W) := by lia
  refine ⟨∑ d : Fin (D + 1), averagePart τ ι (h_card d) ρ t η, fun a ha ψ ↦ ?_, fun α hα ↦ ?_,
    fun J ψ h_deg hψ ↦ ?_⟩
  · simp [averagePart_conjSubst τ ι _ ρ t η hη_adj ⟨a, ha⟩]
  · simp [averagePart_monomial_eq_zero_of_lt τ ι _ ρ t η hα]
  · have h_diff : (∑ d : Fin (D + 1), averagePart τ ι (h_card d) ρ t η) ψ -
        evalAtOne ((p : O) ^ (k ^ 2 * f)) ψ =
          -∑ d : Fin (D + 1), largeWeightTrace τ ι (h_card d) ρ t η ψ := by
      simp [averagePart_apply, sum_trace_dualOperator τ h_const h_deg]
    rw [h_diff]
    exact neg_mem (sum_mem fun d _ ↦ largeWeightTrace_mem τ ι (h_card d) ρ t η hη_adj hψ)

end New.Average
end GRHReadable
end


