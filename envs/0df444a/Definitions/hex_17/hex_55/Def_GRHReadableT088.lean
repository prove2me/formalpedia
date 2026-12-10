-- Prove2me | Definitions.hex_17.hex_55.Def_GRHReadableT088
-- name    : GRHReadableT088
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:29:20.33892+00:00
-- url     : https://prove2.me/theorems/175567a9-e95e-555d-83a0-9952530f076f
-- title:
--   Definitions bundle GRHReadableT088 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 32 declarations of that development: 6 definitions, 3 inductive types or structures and 23 theorems. The definitions and types are `GRHReadable.New.IsFromU1`, `GRHReadable.New.IsImage`, `GRHReadable.New.IsInvariantDistribution`, `GRHReadable.New.Selmer.AuxPrimeData`, `GRHReadable.New.TestFunction.conjugate`, `GRHReadable.New.TestFunction.eval`, `GRHReadable.New.ThetaObject.HasSpanningCoords`, `GRHReadable.New.Variety.HodgeTatePair.twistForms`, `GRHReadable.New.fibreIntegral`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.FibreIntegral`, `Lib.Cohomology.PointClass.LinearIndependence`, `Lib.GaloisRep.Main.Defs`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.PadicComparison.HodgeTate.GaloisWeight`, `Lib.Shimura.GoodReduction.MultiplicativeNorm`, `Lib.Shimura.ThetaModuli.ThetaFamilyRigidity`, `Lib.Shimura.Uniformisation.AppellHumbert`, `Lib.Shimura.Uniformisation.BallModel`, `New.Congruences.Selmer.AuxiliaryPrimes`.
--
--   **Imports.** It imports the bundles `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT065`, `GRHReadableT069`, `GRHReadableT070`, `GRHReadableT071`, `GRHReadableT072`, `GRHReadableT073` and `GRHReadableT074` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT103`, `GRHReadableT104`, `GRHReadableT105` and `GRHReadableT106`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_44.hex_21.Def_GRHReadableT062
import Definitions.hex_36.hex_f4.Def_GRHReadableT065
import Definitions.hex_92.hex_46.Def_GRHReadableT069
import Definitions.hex_e7.hex_63.Def_GRHReadableT070
import Definitions.hex_9f.hex_b9.Def_GRHReadableT071
import Definitions.hex_ef.hex_4a.Def_GRHReadableT072
import Definitions.hex_32.hex_73.Def_GRHReadableT073
import Definitions.hex_4a.hex_9b.Def_GRHReadableT074

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.FibreIntegral
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.TestFunction end GRHReadable.New.TestFunction
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integration over the fibres of a conjugation map

A group `Γ` acts on a group `G` by conjugation through `j : Γ → G`. Let `X` be a slice of a closed
set `C ⊆ G` (`IsSlice`): the map `(g, y) ↦ g y g⁻¹` from `Γ × X` onto `C` is open in the sense of
`IsSlice.eventually_exists_conj_mem`, and its fibres are the orbits of a closed subgroup `H` of `Γ`.
The file proves two steps of the descent of invariant distributions from `C` to `X`.

* Step 1, images. Integration over the fibres takes a test function `Ψ` on `Γ × G` to a test
  function on `C`. A test function on `G` that extends it is an image of `Ψ` (`IsImage`), and one
  exists (`IsSlice.exists_isImage`).
* Step 2, Haar measure. An invariant distribution on `C` kills the image of `Ψ` as soon as the
  integrals of `Ψ (·, y)` over `Γ` vanish for all `y ∈ X`
  (`IsInvariantDistribution.eq_zero_of_isImage`).

Functions on `Γ × X` and on `C` are handled as restrictions of test functions on `Γ × G` and on `G`.

Notions from other files:
* `TestFunction G`: the locally constant functions of compact support from `G` to `ℂ`.
* `TestFunction.translate (a, b) f`: the test function `x ↦ f (a⁻¹ * x * b)`.
* `compactMean ρ L x`: the mean of the orbit of the vector `x` under a compact subgroup `L`.

## Relation to the literature

Known result: descent of invariant distributions to a slice, after Harish-Chandra.
-/

open _root_.GRHReadable.Set _root_.Set _root_.Topology _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Pointwise

namespace New
/-! ### Conjugation of test functions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

/-- The action of `Γ` on the test functions on `G` by conjugation through `j : Γ → G`. -/
def TestFunction.conjugate (j : Γ →ₜ* G) : Representation ℂ Γ (TestFunction G) :=
  TestFunction.translate.comp (j.toMonoidHom.prod j.toMonoidHom)

/-! ### Test functions on products and on closed subsets -/

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The value of a test function at a point, as a linear form. -/
def TestFunction.eval (x : Y) : TestFunction Y →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (TestFunction Y).subtype

end Space

/-! ### Invariant distributions -/
open _root_.GRHReadable.New.TestFunction

/-- `I` is an invariant distribution on `C`: a linear form on the test functions on `G` that is
invariant under conjugation by `Γ` and depends only on the restriction to `C`. -/
structure IsInvariantDistribution (j : Γ →ₜ* G) (C : Set G) (I : TestFunction G →ₗ[ℂ] ℂ) :
    Prop where
  /-- `I` is invariant under conjugation by `Γ`. -/
  map_conjugate : ∀ (g : Γ) (f : TestFunction G), I (conjugate j g f) = I f
  /-- `I` kills the test functions that vanish on `C`. -/
  eq_zero : ∀ f : TestFunction G, (∀ y ∈ C, f.1 y = 0) → I f = 0

/-! ### Uniqueness of Haar measure, with a parameter (for Step 2) -/

/-! ### Step 1: slices and images -/

variable {G Γ : Type} [Group G] [TopologicalSpace G]
  [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ]

/-- The integral of `Ψ` over the orbit `{(g h, h⁻¹ y h) | h ∈ H}` of `(g, y)`, for a measure `ν` on
`H`; here `h` acts on `y` through `j`. -/
noncomputable def fibreIntegral (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H)
    (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) : ℂ :=
  ∫ h : H, Ψ.1 (g * h, (j h)⁻¹ * y * j h) ∂ν

/-- `f` is an image of `Ψ`: its value at `g y g⁻¹`, for `g ∈ Γ` and `y ∈ X`, is the integral of `Ψ`
over the `H`-orbit of `(g, y)`. -/
def IsImage (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H) (X : Set G) (Ψ : TestFunction (Γ × G))
    (f : TestFunction G) : Prop :=
  ∀ g : Γ, ∀ y ∈ X, f.1 (j g * y * (j g)⁻¹) = fibreIntegral j ν Ψ g y

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.LinearIndependence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.CommAlg end GRHReadable.New.Variety.CommAlg
namespace GRHReadable.New.Variety.CutsOutLocus end GRHReadable.New.Variety.CutsOutLocus
namespace GRHReadable.New.Variety.EtaleChart end GRHReadable.New.Variety.EtaleChart
namespace GRHReadable.New.Variety.IsCoordsWithUnit end GRHReadable.New.Variety.IsCoordsWithUnit
namespace GRHReadable.New.Variety.projSpace end GRHReadable.New.Variety.projSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge–Tate map keeps classes of points on a projective variety linearly independent

Let `k` be an algebraically closed field with a map to `Q̄_p`, and let `Y` be a projectively
embedded scheme whose points over `k`-algebras (`New.Variety.algPointsOf`; `PointsIn Y A` is the set
of points of `Y` with values in a `k`-algebra `A`, and `structureMap` is the map `k ⟶ A`) are
covered by charts with `d` étale coordinates (`New.Variety.HasAtlas`). The Hodge–Tate map
`New.Variety.hodgeTateMap d` sends the distinct classes of `k`-points of `Y` to linearly independent
elements.

* `New.Variety.linearIndepOn_hodgeTateMap_pointClass`: the main result.
* `New.Variety.exists_map_separating_class`: for a `k`-point `z₀` and finitely many other points, a
  map `j` to `Y` whose pull-back kills the classes that differ from that of `z₀` and keeps the
  Hodge–Tate image of the class of `z₀` non-zero.

The map `j` is an open part of the graph of a linear projection of the component of `z₀` to
projective space, chosen by Noether normalisation (`New.Variety.exists_generic_chart`,
`New.Variety.exists_etale_projection`). Over a suitable `k`-point `Q` of projective space the
projection is étale and its fibre consists of points with the class of `z₀`. Pull-back along the
projection is injective and the Hodge–Tate image of the class of `Q` is non-zero, so the Hodge–Tate
image of the class of `z₀` is non-zero too.

Notions from other files:
* `New.Variety.pointClass d z`: the class of the `k`-point `z` in the Hodge cohomology of degree
  `d`.
* `New.Variety.IsCoordsWithUnit L x v`: `v` is a vector of homogeneous coordinates of the point `x`
  for the embedding `L`, and some entry of `v` is a unit.
* `New.Variety.CutsOutLocus.IsHomogeneousSolution k g v`: every homogeneous polynomial over `k` that
  vanishes at `g` vanishes at `v`, that is, `v` lies on the cone cut out at `g`.
* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the values `evalForms Λ g` of the linear
  forms `Λ j` satisfy no non-zero homogeneous relation, and the cone of `g` is integral over them.
* `New.Variety.EtaleChart d X`: a `k`-algebra `c.coordRing` with `d` étale coordinates and a point
  `c.point` of `X` with values in `c.coordRing`, whose images `c.locus` (the points
  `X.map φ c.point`) make its spectrum an open subfunctor of `X`.

## Relation to the literature

Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.
This file proves only that the Hodge–Tate images of the distinct point classes are linearly
independent, without duality or a trace map. Non-vanishing on projective space is imported
(`New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero`) and carried to a smooth projective variety
by transfer along a finite linear projection. Source: Faltings, p-adic Hodge theory, JAMS 1 (1988)
(compatibility with traces and cycle classes); for transfer, Suslin–Voevodsky, Singular homology of
abstract algebraic varieties, Invent. Math. 123 (1996), §§4–6.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.CommAlgCat _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Variety.CutsOutLocus _root_.GRHReadable.New.Variety.IsCoordsWithUnit _root_.GRHReadable.New.Variety.projSpace _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.RingHom _root_.Fin _root_.GRHReadable.New.Variety.CommAlg _root_.IsLocalization _root_.IsLocalization.Away _root_.Field _root_.Submodule _root_.Algebra _root_.CategoryTheory.Algebra _root_.Field.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.EtaleChart _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory

attribute [local instance] FractionRing.liftAlgebra FormallyEtale.of_isSeparable

/-- Let `Γ` be the graph of the projection of `Y` to projective space by the linear forms `Λ`:
the pairs `(x, [Λ(v)])` where `v` are coordinates of `x` with a unit entry and the values `Λ(v)`
generate the unit ideal (`hΓ`). If the first projection `Γ → Y` is a monomorphism, then `Γ` is
covered by charts of the dimension `d` of `Y`. -/
lemma New.Variety.isChartCovered_graph_projection {k : Type} [Field k] [CharZero k]
    {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d n : ℕ}
    [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1}
    {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k n)}
    (hΓ : ∀ (A : CommAlg k) (x : (algPointsOf k R Y ⊗ projSpace k n).obj A),
      x ∈ Γ.obj A ↔
        ∃ (v : ι → A) (h : Ideal.span (Set.range (evalForms Λ v)) = ⊤),
          IsCoordsWithUnit L x.1 v ∧ x.2 = projSpace.mk (evalForms Λ v) h)
    [Mono (Γ.ι ≫ fst (algPointsOf k R Y) (projSpace k n))] :
    IsChartCovered d Γ.toFunctor := by
  refine ⟨fun K hK ⟨⟨x, _⟩, hx⟩ ↦ ?_⟩
  obtain ⟨v, h_span, hv, -⟩ := (hΓ K _).mp hx
  let h_field : Field K := hK.toField
  -- Shrink a chart of `Y` at `x` to where some value `g` of `Λ` is a unit.
  obtain ⟨a, ζ, v', rfl, hv'⟩ := exists_chart_coords (d := d) L x hK
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, u • ζ ∘ v' = v := (hv'.comp ζ).exists_unit_smul_eq hv
  obtain ⟨i, hi⟩ := exists_isUnit_of_span_eq_top h_span
  let g : a.coordRing := evalForms Λ v' i
  have h_unit : IsUnit (evalForms Λ (CommAlg.toAway g ∘ v') i) := by
    rw [show evalForms Λ (CommAlg.toAway g ∘ v') = (toAway g).hom' ∘ evalForms Λ v' from
      evalForms_map Λ (toAway g).hom' v']
    exact (exists_toAway_comp_iff g (toAway g)).mp ⟨𝟙 _, rfl⟩
  -- The chart `a.away g` lifts to `Γ`, and it contains `x` since `ζ g` is a unit.
  refine ⟨(a.away g).comap (Γ.ι ≫ fst (algPointsOf k R Y) (projSpace k n))
      ⟨(_, _), (hΓ ..).mpr ⟨_, span_eq_top_of_isUnit i h_unit, hv'.comp _, rfl⟩⟩ rfl,
    (range_pointMap_eq_preimage_locus _ (Γ.ι ≫ fst (algPointsOf k R Y) (projSpace k n)) rfl).ge _
      ((a.mem_locus_away g ζ).mpr ?_)⟩
  simpa [u.smul_def] using hi
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.Defs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weights, Hecke polynomials, eigenforms and the filter of most Frobenii

The automorphic side concerns functions `f` on the finite adelic points `New.Gf E n` of the definite
unitary group, with values in a complex vector space, under right translation `New.rightRegular`. At
a split place `w` (one with `star w ≠ w`), `GL n (E_w)` acts through `New.ofSplitPlace`, and
`q = New.FinPlace.q w` is the order of the residue field. We define weights and their jumps, Hecke
polynomials built from the eigenvalues of the Hecke operators `New.heckeSplit`, and eigenforms.

## Main definitions and results

* `New.Weight`, `New.jumps`: weights, and the multiset of integers attached to an embedding.
* `New.heckePoly`, `New.HasHeckePolyAt`: the polynomial made from the eigenvalues of the Hecke
  operators `New.heckeSplit`, and the statement that `f` is spherical at `w` with this polynomial.
* `New.IsEigenform`, `New.IsSphericalOff`: eigenforms at almost all places of prime norm, and at all
  split places outside a finite set and its conjugate.
* `New.HasHeckePolyAt.isMonicOfDegree`: the Hecke polynomial of a nonzero spherical eigenvector
  (`New.HasHeckePolyAt`) of rank `n` is monic of degree `n`.
* `New.mostFrobenii`: the filter. `New.mostFrobeniiAt` adds that the Frobenius element `frob` tends
  to `g`.
* `New.dense_of_mostFrobenii`: a property of most Frobenius elements holds on a dense set; hence the
  filters `New.mostFrobeniiAt` are not trivial.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.stdLevel`: The subgroup K_0 = G_f ∩ GL_n(Ô) of the finite adelic unitary group, the
  stabiliser of the standard lattice Ô^n.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.GaloisRep.LocalGlobal.LabelCompatibility` and
`Lib.ClassField.Global.Chebotarev` for sources.
-/

noncomputable section

/-!
## Weights, Hecke polynomials and eigenforms on the definite unitary group

Besides the notions of the file head, this section defines `New.HasLabel`, a condition on the action
of `GL n` of the residue field at `w`.
-/

/-!
## Coefficients and monicity of Hecke polynomials; distinct jumps

* `New.coeff_heckePoly`: the coefficients of
  `New.heckePoly q N t = ∑ j, (-1) ^ j q ^ (j choose 2) t j X ^ (N - j)`.
-/

/-!
## The filter of most Frobenii and density by Chebotarev

A filter that expresses that a property holds for most Frobenius elements.
-/

section FrobeniusFilter

open _root_.Filter _root_.Topology

namespace New

variable (E : Type) [Field E] [EmbeddedNumberField E]

variable {E}

/-- Let `φ` be an open embedding of `Gal(Ω/E)` in `Gal(Ω/F)`, `π` a map from the finite places of
`E` to those of `F`, and `X` a set that contains most Frobenius data over `E`. Then for most data
`y` over `F`, the set `X` contains every datum over `E` whose place and Frobenius element are sent
by `π` and `φ` to those of `y`. -/
lemma eventually_mostFrobenii_of_isOpenEmbedding {F : Type} [Field F] [EmbeddedNumberField F]
    {φ : Gal(Ω/E) → Gal(Ω/F)}
    (hφ : IsOpenEmbedding φ) (π : FinPlace E → FinPlace F) {X : Set (FrobeniusDatum E)}
    (hX : X ∈ mostFrobenii E) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ x : FrobeniusDatum E, π x.place = y.place → φ x.frob = y.frob → x ∈ X := by
  intro V hV hV_ne
  by_cases h_meet : (φ ⁻¹' V).Nonempty
  · -- Push forward the open set `O` that `hX` gives in `φ ⁻¹' V`; the exceptional places of `F`
    -- lie in the image under `π` of the finitely many exceptional places of `E`.
    obtain ⟨O, hO_sub, hO_open, hO_ne, h_cofinite⟩ :
        ∃ O ⊆ φ ⁻¹' V, IsOpen O ∧ O.Nonempty ∧
          ∀ᶠ w : FinPlace E in cofinite,
            ∀ (A : ClosurePlace) (s : Gal(Ω/E)) (hp : w.q.Prime) (hA : IsPlaceOver A w)
              (hs : IsFrob A w.q s⁻¹), s ∈ O → (⟨w, A, s, hp, hA, hs⟩ : FrobeniusDatum E) ∈ X :=
      hX (φ ⁻¹' V) (hV.preimage hφ.continuous) h_meet
    refine ⟨φ '' O, Set.image_subset_iff.2 hO_sub, hφ.isOpenMap O hO_open, hO_ne.image φ, ?_⟩
    filter_upwards [(h_cofinite.image π).compl_mem_cofinite] with v hv A s hp hA hs hs_mem x hw hφx
    have h_frob_mem : x.frob ∈ O := hφ.injective.mem_set_image.1 (by rwa [hφx])
    -- were `x` outside `X`, its place would be exceptional and `v = π x.place` in the image
    by_contra hx_not_mem
    refine hv ⟨x.place, fun h_good ↦ hx_not_mem ?_, hw⟩
    exact h_good x.valuationSubring x.frob x.prime_q x.isPlaceOver x.isFrob_inv h_frob_mem
  · -- If `V` misses the range of `φ`, the condition is vacuous on `V` itself.
    refine ⟨V, subset_rfl, hV, hV_ne, .of_forall fun v A s hp hA hs hs_mem x hw hφx ↦ ?_⟩
    exact absurd ⟨x.frob, show φ x.frob ∈ V by rwa [hφx]⟩ h_meet

end New

end FrobeniusFilter

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer modules, Tate twists, components of cocycles and places above a prime

`E` is a CM field and `Ω ⊇ E` is an algebraic closure of `ℚ`. The class `New.CMFieldWithRoot5040`
bundles these hypotheses on `E` with a primitive root of unity of order `5040`. Linear conditions on
functions `Gal(Ω/E) → n → B` are sets of relations, and `New.obeying R B` is the module of functions
that obey all of `R`. Over `ℚ` we define modules of cocycles for the inverses of characters
`Υ = cyc ^ e * ψ`, into which Selmer groups over cyclotomic fields decompose, and we prove basic
facts on places of `Ω` above a rational prime for use with Gauss sums.

## Main definitions and results

* `New.IsFromU1`: Galois characters that come from idele class characters through `x ↦ x / x̄`.
* `New.selmerModule`: locally constant cocycles, unramified outside `S`, that obey the relations
  `L`.
* `New.Selmer.tateTwist`, `New.Selmer.shaOdd`: the Tate twist `Λ(-e)` and a module of cocycles that
  for `e ≠ 0` describes the odd part of `Ш¹`.
* `New.cyclotomicPowDirichlet l e ψ`: the character of `Gal(Ω/ℚ)` with values in `Oˣ` that is the
  `e`-th power of the `l`-adic cyclotomic character times the Dirichlet character `ψ` modulo `N`.
  The latter is read through the action on `N`-th roots of unity.
* `New.OddPart.component l e ψ ν`: the component for `Υ = cyc ^ e * ψ`, with values in `O / l ^ ν`.

Notions from other files:
* `New.cyclotomicChar`, `New.cyclotomicCharIn Λ`: the `ℓ`-adic cyclotomic character `cyc`, with
  values in `ℤ_[ℓ]ˣ` and in `Λˣ`.
* `New.cycloGalGroup`: The subgroup of Gal(ℚ̄/ℚ) fixing all N-th roots of unity: the absolute Galois
  group of ℚ(ζ_N).
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `Set.conjClosure`: The set S ∪ S̄ of the finite places in S and their complex conjugates.

## Relation to the literature

Known; see `Lib.Cyclotomic.OddSha`, `Lib.ClassField.Global.CMSplittingCharacters`,
`Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds`,
`Lib.ClassField.GaloisCohomology.KummerCyclicClasses` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

/-!
## Selmer modules, Tate twists and the odd part of Ш

* `New.cmConj`, `New.conjGal`: a chosen complex conjugation `c` and the map `g ↦ c g c`.
-/

namespace New

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C : Type*} [CommMonoid C]

/-! ### Valuation, places and complex conjugation -/

variable {E} {G O O' n : Type _} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Monoid G]

/-! ### Characters that come from the norm-one torus -/

/-- The Galois character `χ` comes from the norm-one torus: `χ(Art x) = η(x / x̄)` for an idele
class character `η` of modulus `I` that is trivial on the local components at `S ∪ S̄`. Here `S`
and `I` are sets of finite places of `E`, `S ∪ S̄` is `Set.conjClosure S`, `x̄` is `star x` and
`Art` is the Artin map `New.artinMap`. -/
structure IsFromU1 (S I : Set (FinPlace E)) (χ : Gal(Ω/E) →* C) where
  /-- `χ` is locally constant. -/
  isLocallyConstant : IsLocallyConstant χ
  /-- `χ(Art x) = η(x / x̄)` for a character `η` of the finite ideles that is trivial on `Eˣ` and on
  the ideles that are units off `S ∪ S̄` and `≡ 1` at the places of `I` off `S ∪ S̄`. -/
  exists_ideleChar : ∃ η : (𝔸f E)ˣ →* C,
    (∀ x : Eˣ, η (principalIdele x) = 1) ∧
    (∀ a ∈ idelesUnitOff (Set.conjClosure S),
      (∀ w ∈ I \ S.conjClosure, Valued.v ((ideleAt w a).val - 1) < 1) → η a = 1) ∧
    ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → χ g = η (x / star x)

/-! ### Twists and Selmer modules -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.GaloisWeight
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleCarrierBaseAlgCarrierObjHodgeTestAddCommGrpCatHodgeCoeff _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Galois twists and the weight of the Hodge–Tate map

An element `g` of `Gal(ℚ̄_p/ℚ_p)` twists a p-adic test `c` by precomposing its structure map
`O_C → R` with `g` (`New.Variety.PadicTest.twist`). The twist leaves the rings `R`, `K = R[1/p]` and
`B = W(R♭)[1/p] / (ker θ)²` unchanged. Write `μ = [ε] − 1` and `χ` for the cyclotomic character.
Suppose `g` fixes `E` and `New.Variety.restrictToPairs ξ` is the image under
`New.Variety.hodgeTateMap h` of a Hodge class defined over `E`, and that `χ(g⁻¹)` is the image in
ℚ̄_p of some `t : k`. Then the twist by `g` multiplies `New.Variety.restrictToPairs ξ` by
`χ(g⁻¹)^h`.

## Main definitions and results

* `New.Variety.thickeningOver.mulMu_twist`: the inclusion `ι : K → B` (multiplication by `μ`)
  changes by the cyclotomic character `χ(g⁻¹)` (`New.cyclotomicGp`), as `g⁻¹ μ ≡ χ(g⁻¹) μ` modulo
  `μ²`.
* `New.Variety.HodgeTatePair.galTwist`: the twist on pairs `(c, K^n)` (`New.Variety.HodgeTatePair`).
* `New.Variety.HodgeTatePair.contractionPow_galTwist`: the classes
  `New.Variety.HodgeTatePair.contractionPow` (the `h`-th power of the contraction class, then the
  projection to degree zero) are compatible with the twist.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product R.
* `New.Variety.thickeningOver.mulMu`: The additive map ι: K → B sending θ(x) to the class of μx,
  where μ = [ε] − 1.
* `New.Variety.HodgeTatePair`: A pair (S,M) of a p-adic test S and a free module M of finite rank
  over T = S[1/p]; `New.Variety.HodgeTatePair.pairAlg` sends it to B_{S,M} = B_S ×_T (T ⊕ M).
* `New.Variety.hodgeTateMap`: The map λ_h: restrict a Hodge class along B_{S,M} → T ⊕ M, apply the
  h-th power of the contraction class, and project ⋀M to degree zero.
* `New.Variety.restrictToPairs`: Restriction along B_{S,M} → T, from the cohomology of N(T) on
  p-adic tests S to that of N(B_{S,M}) on pairs. `New.Variety.PairRestrictBijective` says that it is
  bijective in all degrees.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

noncomputable section

namespace New.Variety

/-! ## Twisting p-adic tests, pairs and contraction classes -/

section GaloisTwist

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PadicTest _root_.MulSemiringAction _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH

variable {p : ℕ} {k : Type} [Field k]

/-- For a `p`-adic test `c` with ring `R`, let `ι = mulMu` be the additive map from `K = R[1/p]` to
`B = W(R♭)[1/p]/(ker θ)²` sending `θ(x)` to the class of `μx`, where `μ = [ε] − 1`. For `g ∈ G_p`,
the `g`-twist of `c` has the same `K` and `B`, and `ι` of `c` at `t` equals `ι` of the twist at
`χ(g⁻¹) t`. Here `χ` is the cyclotomic character, and `χ(g⁻¹)` is mapped into `K` by the structure
map `ℂ_p → K`. -/
lemma thickeningOver.mulMu_twist [EmbeddedInQpBar p k] (g : Gp p) (c : PadicTest)
    (t : c.GenericRing) :
    mulMu c t = mulMu (PadicTest.twist g c)
        (c.genericStructureMap (algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicGp g⁻¹).val) * t) := by
  -- The ring `c.Thickening` is the same for `c` and its twist `c'`, but the structure map is
  -- twisted by `g`. So `μ` for `c` is `g⁻¹ • μ ≡ χ(g⁻¹) μ` for `c'`, modulo `μ²`, which is zero in
  -- `c'.Thickening`.
  let c' : PadicTest := PadicTest.twist g c
  obtain ⟨x, rfl⟩ : ∃ x : c.Thickening, c.thickeningProj x = t := c.thickeningProj_surjective t
  obtain ⟨a, ha⟩ : ∃ a : Ainf, g⁻¹ • mu - (cyclotomicGp g⁻¹ : ℤ_[p]) • mu = mu ^ 2 * a :=
    Lift.mu_sq_dvd_smul_mu_sub g⁻¹
  have h_tw (a : Ainf) :
      algebraMap Ainf c.Thickening (g • a) = algebraMap Ainf c'.Thickening a := by
    refine congrArg (algebraMap (WittVector p c.TiltRing) c.Thickening) ?_
    ext
    exact (congrArg _ (pow_one _)).trans (tiltMap_comp ..).symm
  have h_mu : mu = g • ((cyclotomicGp g⁻¹).val • mu + mu ^ 2 * a) :=
    inv_smul_eq_iff.mp (eq_add_of_sub_eq' ha)
  have h_sq : algebraMap Ainf c'.Thickening mu ^ 2 = 0 :=
    c'.ker_thickeningProj_sq.le (Ideal.pow_mem_pow c'.thetaGeneric_mu 2)
  rw [mulMu_thickeningProj, h_mu, h_tw]
  -- On the right, lift the scalar to `c.Thickening` along `c.uniqueLift` and move it out of `mulMu`
  -- by `mulMu_proj_mul`. `erw`: the thickening and the generic ring of `c'` are those of `c` only
  -- up to unfolding the twist
  erw [← c.thickeningProj_uniqueLift, mulMu_proj_mul, mulMu_thickeningProj, AlgHom.commutes]
  simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, h_sq]
  -- what remains is associativity, in rings that agree only up to unfolding the twist
  exact mul_assoc _ _ _

/-- The identity of the exterior algebra of K^n, K = R[1/p], as a natural map from
`New.Variety.HodgeTatePair.formCoeff` to `New.Variety.HodgeTatePair.formCoeff` composed with the
g-twist. -/
def HodgeTatePair.twistForms [EmbeddedInQpBar p k] (g : Gp p) :
    formCoeff ⟶ galTwist g ⋙ formCoeff where
  app X := ofHom (AddMonoidHom.id (ULift
    (ExteriorAlgebra X.test.GenericRing ((toHodgeTest.obj X).Index → X.test.GenericRing))))

-- Unsealed, the closing `rfl` unfolds `contraction` instead of comparing its arguments.
seal contraction in
/-- The class `contractionPow h` is compatible with the `g`-twist. Restrict it along the twist of
pairs. Compose it with the identification `twistGenericCoeff g` of the coefficients. Then pull it
back along the identification `twistForms g` of the exterior algebras. The result is the class
`contractionPow h` itself. -/
lemma HodgeTatePair.contractionPow_galTwist [EmbeddedInQpBar p k] (g : Gp p) (h : ℕ) :
    pullbackAlong (twistForms g)
        (comp (TotalH.map (restrictAlong (galTwist g)) (contractionPow h))
          (TotalH.homClass (toTest.whiskerLeft (twistGenericCoeff g)))) =
      contractionPow h := by
  induction h with
  | zero =>
    -- both sides are the class of the projection to degree zero
    rw [contractionPow, map_homClass, pullbackAlong_pullbackAlong]
    -- `erw`: the exterior algebras of `Index → baseAlg` and of `Index → X.test.GenericRing` carry
    -- the same module structure only up to unfolding, so `homClass_comp` matches only with `erw`
    erw [← homClass_comp]
    rfl
  | succ h ih =>
    -- Move `twistForms g` past the class of the cocycle `contractionCocycle`, then use the
    -- induction hypothesis. The side goal, that `twistForms g` carries the twisted cocycle to
    -- `contractionCocycle`, holds by definition.
    rw [contractionPow, map_comp_assoc, Cocycle.map_cohomClass_restrict,
      ← comp_assoc_of_sq (contractionCocycle.cohomClass_naturality ..), ih]
    exact fun _ _ _ ↦ rfl

end GaloisTwist

/-! ## Galois action in weight h -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.MultiplicativeNorm
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Good reduction of theta tori from shift bounds on kernels of multiplications

The file gives a criterion for the main condition of good reduction of a torus `V / L` with
multiplications `New.ThetaTori.IsHermitianAction`. The condition
(`New.ThetaTori.HasMultiplicativeNorm`) is that the sup norm of sizes of theta functions is
multiplicative at the valuation `v`. The tool is a shift bound: `A.HasShiftBound v w C` (`w` has
the constant `C` in degree `A`) says `φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)` for all sizes `φ` of theta
functions of degree `A` and all torsion points `y`. Constants are obtained on the kernels of
multiplications `c` and descend along `c`, which gives multiplicativity.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction.hasShiftBound_one_of_ker`: under arithmetic conditions on `c`,
  its kernel has the constant `1`.
* `New.ThetaTori.IsHermitianAction.hasShiftBound_of_torsionAction`,
  `New.ThetaTori.IsHermitianAction.eventually_hasShiftBound`: a constant descends along `c`; some
  constant exists.
* `New.ThetaTori.IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound`: if such `c`
  have arbitrarily small inverses, `New.ThetaTori.HasMultiplicativeNorm` holds.
* `New.ThetaTori.hasMultiplicativeNorm_of_expanding`: the multiplicative norm from arithmetic
  conditions on `R`, `B` and `p`.
* `New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one`: let `v` be a valuation on `ℂ`
  whose valuation ring receives `𝓞 E` compatibly with `Φ v₀`, over a prime that is good for `D`.
  Then a theta torus has good reduction for `v`, and the order of `D.dualTorsion` is a unit.

Notions from other files:
* `New.ThetaTori.IsHermitianAction.multiplier`: The canonical multiplier x ↦ exp(πi E(βx, x)) of the
  hermitian data, where E is the Riemann form of B.
* `New.ThetaTori.HasGoodReduction`: a polarisation whose dual lattice is mapped into the lattice by
  a `v`-unit, a level `r > 1` that is a `v`-unit, and a multiplicative sup norm of theta functions
  on the torsion points.

## Relation to the literature

Known result: Good reduction of unitary PEL abelian varieties, in analytic form without toric
degeneration. Suppose a torus with polarisation prime to p has non-unit multipliers that expand
arbitrarily, divide a power of p and are prime to their conjugates, and whose conjugates have unit
determinant on the Lie algebra. Then the supremum of a valuation of theta values at torsion points
is multiplicative. Source: K.-W. Lan, Elevators for degenerations of PEL structures, Math. Res.
Lett. 18 (2011); R. Kottwitz, Points on some Shimura varieties over finite fields, J. Amer. Math.
Soc. 5 (1992), §5 (division algebra case); for the CM case B. Conrad, Semistable reduction for
abelian varieties (notes), Prop. 6.3, after Serre and Tate, Ann. of Math. 88 (1968).
-/

/-!
## Shift bounds on kernels of multiplications and the multiplicative norm

Conventions: `h.normShift x` is translation of functions by `x` with the factor of automorphy of
`B`, divided by the multiplier `h.multiplier x`; `h.MulKernel c` is `c⁻¹ L / L`. The size
`New.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is `v (exp (-B x x / 2) * f x)`.
`New.ThetaTori.LatticeForm.sizes` is the set of sizes of theta functions of a given degree `B`, for
every multiplier `χ` such that `(B, χ)` is of ample type (`New.ThetaTori.IsAmpleType`:
Appell–Humbert data with positive Riemann form, `χ` of finite order on `L`).
-/

namespace New.ThetaTori.IsHermitianAction

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.NNReal _root_.NNReal _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.GRHReadable.Ideal _root_.Ideal _root_.Filter _root_.FiniteDimensional

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {f : V → ℂ}
  {β c d : R} [IsFullRankLattice L]
  (h : IsHermitianAction L B F β) {v : Valuation ℂ ℝ≥0} [NeZero c] [NeZero d] {A : LatticeForm L}

include h

/-! ### Normalised translations, sizes and torsion points -/

variable [Module.Finite ℤ R]

/-! ### The theta identity and the kernel of a multiplication -/

/-- Let `d = star c`. The averaged pull-back of a theta function with the canonical multiplier is
again one. -/
lemma averagedPullback_mem_thetaSpace (hd : star c = d) {t : V → ℂ}
    (ht : t ∈ B.thetaSpace h.multiplier) :
    h.averagedPullback c d t ∈ B.thetaSpace h.multiplier := by
  -- The pull-back `t ∘ F c ∘ (F d)⁻¹` is fixed by the normalised translations by `d L`, so a
  -- translation by `d x ∈ L` only permutes the terms of the sum over the kernel of `d`.
  obtain ⟨t_diff, t_fixed⟩ : Differentiable ℂ t ∧ ∀ l ∈ L, h.normShift l t = t :=
    mem_thetaSpace_iff_normalizedShift.mp ht
  have pullback_fixed (l : V) (hl : l ∈ L) :
      h.normShift (F d l) (t ∘ F c ∘ (F d).inverse) = t ∘ F c ∘ (F d).inverse := by
    rw [h.normShift_comp_inverse_eq hd l t, t_fixed _ (h.map_mem c l hl)]
  rw [mem_thetaSpace_iff_normalizedShift]
  constructor
  · simp [averagedPullback, normalizedShift, canonicalMultiplier, funLeft]
    fun_prop
  · refine (action_isInvertible (F := F) d).surjective.forall.mpr fun x hx ↦ ?_
    simpa [averagedPullback, funLeft] using
      h.normShift_sum_eq_char_smul d pullback_fixed 1 ⟨x, hx⟩ rfl

/-- Let `d = star c`, and let `c` and `d` act as the identity on the dual lattice modulo `L`. For
`a` in the dual lattice and a theta function `t` with the canonical multiplier, the averaged
pull-back of the normalised translate of `t` by `a` is the normalised translate by `a` of the
averaged pull-back of `t`. -/
lemma averagedPullback_normShift_of_mem_dualLattice (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    {a : V} (ha : a ∈ B.dualLattice) {t : V → ℂ} (ht : t ∈ B.thetaSpace h.multiplier) :
    h.averagedPullback c d (h.normShift a t) = h.normShift a (h.averagedPullback c d t) := by
  -- On theta functions `normShift y` equals `normShift a` whenever `y - a ∈ L`, as for `y = c a`
  -- and `y = d a`. In between, `normShift (c a)` passes through the pull-back as `normShift (d a)`,
  -- which commutes with the terms of the sum.
  have shift_eq (y : V) (hy : y - a ∈ L) {s : V → ℂ} (hs : s ∈ B.thetaSpace h.multiplier) :
      h.normShift y s = h.normShift a s := by
    have s_fixed : h.normShift (y - a) s = s :=
      (mem_thetaSpace_iff_normalizedShift.mp hs).2 _ hy
    have phase : B.riemannPhase (F β a) (y - a) = 1 :=
      h.riemannPhase_eq_one ha (h.map_mem (star β) _ hy)
    calc h.normShift y s = h.normShift (a + (y - a)) s := by rw [add_sub_cancel]
      _ = h.normShift a (h.normShift (y - a) s) := by
        simp only [normShift, h.isAppellHumbert.normalizedShift_normalizedShift
          h.riemannForm_apply_beta_eq_sub,
          phase, one_smul]
      _ = h.normShift a s := by rw [s_fixed]
  have phase_one (z : h.MulKernel d) : B.riemannPhase (F d a) (F d z.out) = 1 := by
    refine h.riemannPhase_eq_one ha ?_
    rw [star_eq_iff_star_eq.mp hd]
    exact h.map_mem c _ (h.map_divLattice_mem d z.out)
  set s : V → ℂ := t ∘ F c ∘ (F d).inverse
  have pull : h.normShift (F c a) t ∘ F c ∘ (F d).inverse = h.normShift (F d a) s :=
    (h.normShift_comp_inverse_eq hd a t).symm
  have term_comm (z : h.MulKernel d) :
      h.normShift (F d z.out) (h.normShift (F d a) s) =
        h.normShift (F d a) (h.normShift (F d z.out) s) := by
    rw [h.normShift_comm (F d a), phase_one z, one_smul]
  calc h.averagedPullback c d (h.normShift a t)
    _ = h.averagedPullback c d (h.normShift (F c a) t) := by rw [shift_eq _ (hc_dual a ha) ht]
    _ = h.normShift (F d a) (h.averagedPullback c d t) := by
      rw [averagedPullback_apply, averagedPullback_apply, LinearMap.sum_apply, LinearMap.sum_apply,
        map_sum, pull]
      exact Finset.sum_congr rfl fun z _ ↦ term_comm z
    _ = h.normShift a (h.averagedPullback c d t) :=
      shift_eq _ (hd_dual a ha) (h.averagedPullback_mem_thetaSpace hd ht)

/-- Let `d = star c`, and let `c` and `d` act as the identity on the dual lattice modulo `L`. The
averaged pull-back acts on the theta functions with the canonical multiplier as a scalar. -/
lemma exists_averagedPullback_eq_smul (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L) :
    ∃ μ : ℂ, ∀ t ∈ B.thetaSpace h.multiplier, h.averagedPullback c d t = μ • t := by
  -- Schur's lemma: on theta functions the operator commutes with the twisted translations by the
  -- dual lattice, because `h.normShift a` is a non-zero multiple of the twisted translation by `a`.
  let Q : Module.End ℂ (B.thetaSpace h.multiplier) :=
    (h.averagedPullback c d).restrict fun _ ht ↦ h.averagedPullback_mem_thetaSpace hd ht
  have Q_commute : ∀ a : B.dualLattice, Commute (h.isAppellHumbert.thetaShiftEnd a) Q := by
    rintro ⟨a, ha⟩
    refine LinearMap.ext fun t ↦ Subtype.ext ?_
    show B.thetaShift a (h.averagedPullback c d t) = h.averagedPullback c d (B.thetaShift a t)
    have shift_eq_smul (s : V → ℂ) : h.normShift a s = (h.multiplier a)⁻¹ • B.thetaShift a s := rfl
    have multiplier_ne : (h.multiplier a)⁻¹ ≠ 0 := by simp [canonicalMultiplier]
    have scaled : (h.multiplier a)⁻¹ • h.averagedPullback c d (B.thetaShift a t) =
        (h.multiplier a)⁻¹ • B.thetaShift a (h.averagedPullback c d t) := by
      have commutes : h.averagedPullback c d (h.normShift a t) =
          h.normShift a (h.averagedPullback c d t) :=
        h.averagedPullback_normShift_of_mem_dualLattice hd hc_dual hd_dual ha t.prop
      rwa [shift_eq_smul, shift_eq_smul, map_smul] at commutes
    exact (smul_right_injective (V → ℂ) multiplier_ne scaled).symm
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, Q = μ • 1 :=
    h.isAppellHumbert.schur_lemma (hp := h.isAmpleType.isPosRiemann) Q_commute
  refine ⟨μ, fun t ht ↦ ?_⟩
  have Q_apply : Q ⟨t, ht⟩ = μ • ⟨t, ht⟩ := by
    rw [hμ, LinearMap.smul_apply, Module.End.one_apply]
  simpa [Q] using congrArg Subtype.val Q_apply

/-- Let `d = star c` with `c` and `d` non-zero, and let `c` and `d` act as the identity on the dual
lattice modulo `L`. There is a number `μ` such that (a) `μ` is the order of `d⁻¹ L / L` times the
mean over `V / L` of `x ↦ K(d x, c x)`, with `K` the Poincaré kernel (a sum over `L`, a theta
function with the canonical multiplier in its second variable, of mean `1` on the diagonal); (b) for
every theta function `t` with the canonical multiplier, the sum over `z ∈ d⁻¹ L / L` (with chosen
representatives `z.out`) of the normalised translates of `t ∘ F c ∘ (F d)⁻¹` by `d z` is `μ • t`. -/
lemma exists_sum_normShift_eq_smul (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L) :
    ∃ μ : ℂ,
      (Nat.card (h.MulKernel d) : ℂ) *
          quotMean L.toAddSubgroup (fun x : V ↦ h.isAppellHumbert.poincareSeries (F d x) (F c x)) =
          μ ∧
      ∀ t ∈ B.thetaSpace h.multiplier,
        (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t := by
  -- The averaged pull-back is a scalar `μ` on theta functions. Testing it on the Poincaré series
  -- and taking the mean over `V / L` computes `μ`.
  obtain ⟨μ, pullback_eq⟩ := h.exists_averagedPullback_eq_smul hd hc_dual hd_dual
  have identity (t : V → ℂ) (ht : t ∈ B.thetaSpace h.multiplier) :
      (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t :=
    pullback_eq t ht
  refine ⟨μ, ?_, identity⟩
  subst hd
  -- the kernel is a theta function of its second variable, with mean `(h.multiplier 0)⁻¹` on the
  -- diagonal
  obtain ⟨-, -, kern_mem, kern_mean, -⟩ :=
    h.isAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean h.pos
  set K : V → V → ℂ := h.isAppellHumbert.poincareSeries
  let G : V → ℂ := fun x ↦ K (F (star c) x) (F c x)
  -- for `t = K (d x)`, at the point `d x`, the term `z` of the sum is `G (x + z)`
  have sum_G (x : V) :
      ∑ z : h.MulKernel (star c), G (x + z.out) = μ * K (F (star c) x) (F (star c) x) := by
    have term (z : h.MulKernel (star c)) :
        h.normShift (F (star c) z.out) (K (F (star c) x) ∘ F c ∘ (F (star c)).inverse)
          (F (star c) x) = G (x + z.out) := by
      simp [G, K, normalizedShift, h.poincareSeries_add, h.adjoint, mul_assoc, thetaShift_apply]
    simpa [term] using congrFun (identity _ (kern_mem (F (star c) x))) (F (star c) x)
  -- the mean of the diagonal does not change under pull-back along `d`
  have diag_pullback : quotMean L.toAddSubgroup (fun x ↦ K (F (star c) x) (F (star c) x)) =
      quotMean L.toAddSubgroup (fun x ↦ K x x) := by
    simpa using quotMean_comp L.toAddSubgroup (F (star c)) (h.isContPeriodic_poincareSeries 1 0)
      (h.map_mem _) (action_isInvertible _).surjective
  -- and `h.multiplier 0 = 1`
  have diag_mean : quotMean L.toAddSubgroup (fun x ↦ K x x) = 1 := by
    simpa [canonicalMultiplier] using kern_mean
  have G_periodic : IsContPeriodic L.toAddSubgroup G := by
    simpa [G, K] using h.isContPeriodic_poincareSeries c 0
  calc (Nat.card (h.MulKernel (star c)) : ℂ) * quotMean L.toAddSubgroup G
    _ = ∑ _ : h.MulKernel (star c), quotMean L.toAddSubgroup G := by simp
    _ = ∑ z : h.MulKernel (star c), quotMean L.toAddSubgroup fun x ↦ G (x + z.out) :=
      sum_congr rfl fun z _ ↦ (quotMean_translate G_periodic _).symm
    _ = quotMean L.toAddSubgroup fun x ↦ ∑ z : h.MulKernel (star c), G (x + z.out) :=
      (integral_finsetSum _ fun z _ ↦ (h.isContPeriodic_poincareSeries c z.out).integrable_out).symm
    _ = μ := by simp [sum_G, diag_pullback, diag_mean]

/-- Let `h` be a hermitian action of `R` on `V/L` (`B` positive definite hermitian with Riemann form
E integral on `L`, `F` preserving `L` with `star` giving adjoints, `star β = 1 - β`). Let `c` and
`d = star c` be coprime and non-zero, with `F d a - a ∈ L` for every `a` in the dual lattice of `B`.
Let `t` be a theta function of type (`B`, χ), where χ is the canonical multiplier x ↦ exp(πi E(βx,
x)), and let `z ≠ 0` lie in the kernel of `d` on `V/L`. Write `normShift x` for the twisted
translation by `x` divided by exp(πi E(βx, x)). Then the sum of
`normShift (F c k.out) (normShift (F c z.out) t)` over `k` in the kernel of `c` on `V/L` vanishes at
every point `x`. -/
lemma sum_normShift_eq_zero (hd : star c = d) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc : IsCoprime c d) {t : V → ℂ} (ht : t ∈ B.thetaSpace h.multiplier) {z : h.MulKernel d}
    (hz : z ≠ 0) (x : V) :
    ∑ k : h.MulKernel c, h.normShift (F c k.out) (h.normShift (F c z.out) t) x = 0 := by
  -- If the sum is not zero, then `c z` lies in the dual lattice, hence in `L`; as `d z ∈ L` and
  -- `c`, `d` are coprime, `z` lies in `L`, that is `z = 0`.
  subst hd
  by_contra hne
  have killed : F (star c) (F c z.out) ∈ L := by simp [action_comm _ c, h.map_mem]
  have t_periodic : ∀ l ∈ L, h.normShift l t = t := (mem_thetaSpace_iff_normalizedShift.mp ht).2
  have fixed (l : V) (hl : l ∈ L) :
      h.normShift (F c l) (h.normShift (F c z.out) t) = h.normShift (F c z.out) t := by
    rw [h.normShift_comm, h.riemannPhase_eq_one (h.riemannForm_integral l hl) killed, one_smul,
      t_periodic _ (h.map_mem _ _ hl)]
  -- Translation by `l ∈ L` fixes the sum (`normShift_sum_eq_char_smul`) and multiplies it by the
  -- commutator of `l` and `c z`. As the sum is not zero, the commutator is `1`: `c z` lies in the
  -- dual lattice.
  have dual_mem : F c z.out ∈ B.dualLattice := by
    intro l hl
    have sum_fixed : h.normShift l (∑ k : h.MulKernel c,
        h.normShift (F c k.out) (h.normShift (F c z.out) t)) =
          ∑ k : h.MulKernel c, h.normShift (F c k.out) (h.normShift (F c z.out) t) := by
      simpa using h.normShift_sum_eq_char_smul c fixed 1
        ⟨(F c).inverse l, by simpa [divLattice]⟩ rfl
    -- every term of the sum is the phase `B.riemannPhase (c k) (c z)` times
    -- `u = normShift (c z) t`, so the sum is a multiple of `u`, and translation by `l` multiplies
    -- `u` by `B.riemannPhase l (c z)`
    have sum_fixed' : ∀ y : V,
        B.riemannPhase l (F c z.out) * h.normShift (F c z.out) t y = h.normShift (F c z.out) t y ∨
          ∑ i : h.MulKernel c, B.riemannPhase (F c i.out) (F c z.out) = 0 := by
      simpa [← sum_mul, funext_iff, h.normShift_comm _ (F c z.out),
        mem_thetaSpace_iff_normalizedShift.mp ht, hl] using sum_fixed
    obtain ⟨h_sum_ne, h_val_ne⟩ :
        ∑ i : h.MulKernel c, B.riemannPhase (F c i.out) (F c z.out) ≠ 0 ∧
          h.normShift (F c z.out) t x ≠ 0 := by
      simpa [← sum_mul, mem_thetaSpace_iff_normalizedShift.mp ht, h.normShift_comm _ (F c z.out)]
        using hne
    have phase_mul : B.riemannPhase l (F c z.out) * h.normShift (F c z.out) t x =
        h.normShift (F c z.out) t x := (sum_fixed' x).resolve_right h_sum_ne
    have phase_eq_one : B.riemannPhase l (F c z.out) = 1 := (mul_eq_right₀ h_val_ne).mp phase_mul
    simpa [riemannForm_swap l, exp_neg, ← fourierChar_eq_one_iff, Circle.ext_iff] using phase_eq_one
  have h_dual_star : F (star c) (F c z.out) - F c z.out ∈ L := hd_dual _ dual_mem
  have cz_mem : F c z.out ∈ L := (L.sub_mem_iff_right killed).mp h_dual_star
  -- `z = a (c z) + b (star c z)` lies in `L`
  obtain ⟨a, b, hab⟩ : ∃ a b : R, a * c + b * star c = 1 := hc
  have comb : F (a * c + b * star c) z.out ∈ L := by
    simpa using add_mem (h.map_mem a _ cz_mem) (h.map_mem b _ (h.map_divLattice_mem _ z.out))
  have z_mem : (z.out : V) ∈ L := by simpa [hab] using comb
  exact hz ((h.out_mem_iff_eq_zero _ z).mp z_mem)

/-- The theta identity. Let `d = star c` with `c` and `d` non-zero and `c ≠ d`, let `c` and `d` be
coprime, and let both act as the identity on the dual lattice modulo `L`. Then there is `μ` with
`μ ^ 8 = det (F d) ^ 8`, that is, `μ` is the determinant of `d` up to an eighth root of unity, such
that for every theta function `t` with the canonical multiplier the sum over `z ∈ d⁻¹ L / L` of the
normalised translates of `t ∘ F c ∘ (F d)⁻¹` by `d z` is `μ • t`. -/
lemma exists_theta_identity (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc_ne_d : c ≠ d) (hc : IsCoprime c d) :
    ∃ μ : ℂ,
      μ ^ 8 = (F d).det ^ 8 ∧
      ∀ t ∈ B.thetaSpace h.multiplier,
        (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t := by
  -- The averaged pull-backs for `(c, star c)` and `(star c, c)` are the scalars `μ` and `ν`. The
  -- means give `ν = #(c⁻¹ L / L) * conj m` and `μ = δ * conj δ * m`, with `δ = det (star c)`;
  -- composing the two identities gives `conj m * μ = 1`, and `m * conj δ` has a real fourth power.
  have h_sub_ne : NeZero (c - d) := ⟨sub_ne_zero.mpr hc_ne_d⟩
  subst hd
  obtain ⟨μ, hμ, identity⟩ := h.exists_sum_normShift_eq_smul rfl hc_dual hd_dual
  obtain ⟨ν, hν, identity_star⟩ := h.exists_sum_normShift_eq_smul (star_star c) hd_dual hc_dual
  set K : V → V → ℂ := h.isAppellHumbert.poincareSeries with hK
  set m : ℂ := quotMean L.toAddSubgroup fun x ↦ K (F (star c) x) (F c x) with hm
  set δ : ℂ := (F (star c)).det
  refine ⟨μ, ?_, identity⟩
  have ν_eq : ν = Fintype.card (h.MulKernel c) * starRingEnd ℂ m := by
    simp [← hν, hm, hK, h.poincareSeries_eq_conj_poincareSeries_star c, quotMean, integral_conj,
      Nat.card_eq_fintype_card]
  have μ_eq : μ = δ * starRingEnd ℂ δ * m := by rw [← hμ, h.card_mulKernel]
  -- Compose the two identities. In the double sum only the terms with `z = 0` survive.
  have conj_m_mul_μ : starRingEnd ℂ m * μ = 1 := by
    obtain ⟨t, ht, x, hx⟩ : ∃ t ∈ B.thetaSpace h.multiplier, ∃ x : V, t x ≠ 0 := by
      simpa [funext_iff] using
        h.isAppellHumbert.exists_mem_thetaSpace_ne_zero (hp := h.isAmpleType.isPosRiemann)
    have double_sum_eq :
        ∑ k : h.MulKernel c, ∑ z : h.MulKernel (star c),
            h.normShift (F c k.out) (h.normShift (F c z.out) t) x =
          ν * (μ * t x) := by
      have at_x : (∑ z : h.MulKernel c, h.normShift (F c z.out))
          ((μ • t) ∘ F (star c) ∘ (F c).inverse) x = ν * (μ * t x) :=
        congrFun (identity_star _ (Submodule.smul_mem _ μ ht)) x
      simpa [smul_smul, ← identity _ ht, h.normShift_comp_inverse_eq, mul_assoc] using at_x
    rw [sum_comm, Fintype.sum_eq_single 0 fun z hz ↦
      h.sum_normShift_eq_zero rfl hd_dual hc ht hz _] at double_sum_eq
    simpa [mem_thetaSpace_iff_normalizedShift.mp ht, h.map_mem, ν_eq, hx, field,
      out_mem_iff_eq_zero] using double_sum_eq.symm
  -- `μ = δ * a` with `a = m * conj δ`; `a * conj a = 1` and `a ^ 4` is real, so `a ^ 8 = 1`
  have conj_pow_four_eq : starRingEnd ℂ m ^ 4 * δ ^ 4 = (m * starRingEnd ℂ δ) ^ 4 := by
    simpa [IsSelfAdjoint, mul_pow] using h.isSelfAdjoint_quotMean_pow c rfl
  have a_mul_conj : m * starRingEnd ℂ δ * starRingEnd ℂ (m * starRingEnd ℂ δ) = 1 := by
    rw [← conj_m_mul_μ, μ_eq, map_mul, Complex.conj_conj]
    ring
  calc μ ^ 8
    _ = δ ^ 8 * ((m * starRingEnd ℂ δ) ^ 4 * (starRingEnd ℂ m ^ 4 * δ ^ 4)) := by
      rw [conj_pow_four_eq, μ_eq]
      ring
    _ = δ ^ 8 * (m * starRingEnd ℂ δ * starRingEnd ℂ (m * starRingEnd ℂ δ)) ^ 4 := by
      rw [map_mul, Complex.conj_conj]
      ring
    _ = δ ^ 8 := by rw [a_mul_conj, one_pow, mul_one]

/-- The constant `1` on the kernel of `c`. Let `c ≠ 0` and `d = star c` be distinct and coprime and
act as the identity on the dual lattice of `B` modulo `L`; let `p` be a prime with `v p < 1`, let
`det d` have valuation `1`, and let `B - A` have a positive Riemann form. Then every torsion point
`w` with `c w ∈ L` and `p ^ n w ∈ L` has the constant `1` in degree `A`, meaning
`(sup φ) ^ 2 ≤ ⨆ x, φ x * φ (x + w)` (`x` over torsion points) for the size function `φ`, taken with
`v`, of every twisted theta function of degree `A`. -/
lemma hasShiftBound_one_of_ker {A : LatticeForm L} {w : torsionPoints L} (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc_ne_d : c ≠ d) {p n : ℕ} (hp : p.Prime) (hv : v p < 1) (h_det : v (F d).det = 1)
    (h_pos : IsPosRiemann (B + -A)) (hw : F c w ∈ L) (hc : IsCoprime c d)
    (hpw : p ^ n • (w : V) ∈ L) :
    A.HasShiftBound v w 1 := by
  -- By `LatticeForm.HasShiftBound.of_isPosRiemann_sub` it is enough to treat the size `φ` of a
  -- theta function `f` of degree `B`. Write `w ≡ d g` with `c g ∈ L`. Translating the theta
  -- identity by `d g` multiplies each term by a `p ^ n`-th root of unity, so the ultrametric
  -- inequality gives `φ y ≤ max (φ (y + w)) (ρ * iSup φ)` with `ρ < 1`, and the first term decides.
  refine .of_isPosRiemann_sub h.isAmpleType h_pos fun f hf y ↦ ?_
  obtain ⟨μ, hμ, identity⟩ := h.exists_theta_identity hd hc_dual hd_dual hc_ne_d hc
  have v_μ : v μ = 1 := by simpa [h_det] using congrArg v hμ
  have hφ : B.sizeAt v f ∈ B.sizes v := .of_mem_thetaSpace h.isAmpleType hf
  set φ : torsionPoints L → ℝ≥0 := B.sizeAt v f with φ_def
  have hP : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  -- `ρ` is the `p ^ n`-th root of `v p`
  let ρ : ℝ≥0 := (powOrderIso _ hP).symm (v p)
  have hρ : ρ < 1 := (powOrderIso _ hP).symm_apply_lt.mpr ((one_pow _).trans_gt hv)
  have v_sub_one {ζ : ℂ} (hζ : ζ ^ p ^ n = 1) : v (ζ - 1) ≤ ρ :=
    (OrderIso.le_symm_apply _).mpr (v.map_sub_one_pow_le_of_pow_eq_one hp hζ)
  obtain ⟨α, γ, hαγ⟩ : ∃ α γ : R, α * c + γ * d = 1 := hc
  let T : torsionPoints L → torsionPoints L := h.torsionAction d
  let g : torsionPoints L := h.torsionAction γ w
  -- `γ d = 1 - α c`, so `w - d g = α (c w)`, which lies in `L` as `c w` does
  have g_eq : (w : V) - T g ∈ L := by
    have h_apply : F d (F γ w) = (w : V) - F α (F c w) := by
      calc F d (F γ w)
        _ = F (γ * d) w := by
          rw [action_comm d γ]
          simp
        _ = F (1 - α * c) w := by rw [eq_sub_of_add_eq' hαγ]
        _ = (w : V) - F α (F c w) := by simp
    show (w : V) - F d (F γ w) ∈ L
    simpa only [T, g, torsionAction, h_apply, sub_sub_cancel] using h.map_mem α _ hw
  have g_mem : F c g ∈ L := by simpa [g, action_comm c] using h.map_mem _ _ hw
  have killed (z : h.MulKernel d) : F d (F c z.out) ∈ L := by simp [action_comm _ c, h.map_mem]
  have step (q : torsionPoints L) : φ (T q) ≤ max (φ (T q + w)) (ρ * iSup φ) := by
    let ζ (z : h.MulKernel d) : ℂ := B.riemannPhase (F c g) (F c z.out)
    have root (z : h.MulKernel d) : ζ z ^ p ^ n = 1 := by
      subst hd
      simpa [ζ, g, action_comm c, ← exp_nsmul, mul_left_comm] using
        h.riemannPhase_eq_one (h.riemannForm_integral _ (h.map_mem γ _ hpw)) (killed z)
    -- compare the identity translated by `d q` with the one translated by `d g` and then `d q`
    let E : ℂ := ∑ z, (ζ z - 1) * h.normShift (F c q) (h.normShift (F c z.out) f) 0
    have diff :
        μ * h.normShift (F d q) f 0 = μ * h.normShift (F d q) (h.normShift (F d g) f) 0 - E :=
      h.mul_normShift_eq_mul_normShift_sub_sum hd identity hf g_mem q
    have error : v E ≤ ρ * iSup φ := by
      refine v.map_sum_le fun z _ ↦ (v.map_mul _ _).trans_le (mul_le_mul' (v_sub_one (root z)) ?_)
      -- the term is the size of `f` at the torsion point `c q + c z`
      let cz : torsionPoints L := ⟨F c z.out, h.mem_torsionPoints (c := d) ⟨F c z.out, killed z⟩⟩
      calc v (h.normShift (F c q) (h.normShift (F c z.out) f) 0)
        _ = φ (h.torsionAction c q + cz) := (h.sizeAt_add (h.torsionAction c q) cz).symm
        _ ≤ iSup φ := le_iSup_of_mem_sizes hφ _
    have h_sub : ((T q + w : torsionPoints L) : V) - (T q + T g : torsionPoints L) ∈ L := by
      simpa using g_eq
    calc φ (T q)
      _ = v (μ * h.normShift (F d q) f 0) := by simp [φ_def, h.sizeAt_eq_normShift, v_μ, T]
      _ ≤ max (v (μ * h.normShift (F d q) (h.normShift (F d g) f) 0)) (ρ * iSup φ) := by
        grw [diff, v.map_sub, error]
      _ = max (φ (T q + w)) (ρ * iSup φ) := by
        rw [factorsThrough_mkQ_of_mem_sizes hφ (a := T q + w) (b := T q + T g)
            (SModEq.sub_mem.mpr h_sub), φ_def, h.sizeAt_add]
        simp [v_μ, T]
  -- Every torsion point is of the form `d q`, so `step` bounds the supremum; in the case
  -- `φ (T q) ≤ φ (T q + w)` use `φ (T q) ^ 2 ≤ φ (T q) * φ (T q + w)`.
  have sup_le : iSup φ ≤ max (NNReal.sqrt (⨆ x, φ x * φ (x + w))) (ρ * iSup φ) := by
    refine ciSup_le ((h.torsionAction_surjective d).forall.mpr fun q ↦ ?_)
    rcases le_max_iff.mp (step q) with hle | hle
    · grw [← le_max_left, le_sqrt_iff_sq_le,
      ← le_iSup_of_mem_sizes (mul_shift_mem_sizes hφ hφ w) (T q),
        ← hle, sq]
    · exact le_max_of_le_right hle
  calc φ y ^ 2
    _ ≤ iSup φ ^ 2 := by grw [le_iSup_of_mem_sizes hφ y]
    _ ≤ ⨆ x, φ x * φ (x + w) := NNReal.sq_le_of_le_max_sqrt_mul hρ sup_le
    _ = 1 * ⨆ x, φ x * φ (x + w) := (one_mul _).symm

variable {w : torsionPoints L}

/-! ### The contraction argument -/

/-- The contraction. Suppose that arbitrarily close to `0` there are linear maps `e` with (a) `e`
right inverse to the action `F c` of some `c ≠ 0` in `R`, and (b) every torsion point `y` with
`c y ∈ L` has the constant `1` in every degree (`A.HasShiftBound v y 1` for every form `A`: for the
size function `φ` of each twisted theta function of degree `A`, `(sup φ)² ≤ sup_x φ(x) φ(x + y)`
over torsion points `x`). Then `HasMultiplicativeNorm v L` holds: for any two forms and twisted
theta functions `f`, `g` of those degrees, the sup norm (with respect to `v`) of `f g` is the
product of the sup norms of `f` and `g`. -/
lemma hasMultiplicativeNorm_of_frequently_hasShiftBound
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
      ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) :
    HasMultiplicativeNorm v L := by
  -- Fix `c` so large that `c^* B - 2 B` is positive. It is enough to show that no torsion point
  -- distorts sizes: `A.HasShiftBound v w 1` for all `A` and `w`.
  have h_tendsto : Tendsto (fun e : V →L[ℂ] V ↦ pullForm e (B + B)) (nhds 0) (nhds 0) := by
    refine Continuous.tendsto' ?_ 0 0 (by aesop)
    simp [continuous_clm_apply]
    fun_prop
  obtain ⟨e, ⟨c, hc_ne, hce, h_ker⟩, h_pos⟩ : ∃ e : V →L[ℂ] V,
      (∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
        ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) ∧
      IsPosRiemann (B + -pullForm e (B + B)) :=
    (h_frequently.and_eventually
      (h_tendsto.eventually h.isAmpleType.isPosRiemann.eventually_add_neg)).exists
  have hc_inst : NeZero c := ⟨hc_ne⟩
  let C : ℝ≥0 := (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2
  have h_const (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w C := by
    obtain ⟨n, hn, hw⟩ : ∃ n : ℕ, n ≠ 0 ∧ n • (w : V) ∈ L := w.property
    -- It is enough to treat a degree `a • B` that exceeds `A`.
    obtain ⟨a, ha, h_exceeds⟩ := (h.isAmpleType.eventually_isPosRiemann_smul_sub A).exists
    have h_mul : IsHermitianAction L (a • B) F β := h.nsmul ha
    suffices h_aB : (a • B).HasShiftBound v w C from
      .of_isPosRiemann_sub h_mul.isAmpleType h_exceeds fun f hf ↦
        h_aB _ (.of_mem_thetaSpace h_mul.isAmpleType hf)
    -- Apply `LatticeForm.HasShiftBound.of_doubling` to the group `W` of `y` with `n • y ∈ L`: if
    -- some constant works on `W` and a constant `D` gives `D * C` in twice the degree, then `C`
    -- works on `W`.
    let W : Submodule ℤ (torsionPoints L) := L.comap (n • (torsionPoints L).subtype)
    refine LatticeForm.HasShiftBound.of_doubling (const W (a • B)) Subtype.val ?_ (fun D hD y ↦ ?_)
      ⟨w, hw⟩
    · -- Some constant works on `W`: each point has one by `eventually_hasShiftBound`, and `W` is
      -- finite modulo `L`.
      let consts (y : torsionPoints L) : Set ℝ≥0 := {D | (a • B).HasShiftBound v y D}
      have h_factors : (fun y : torsionPoints L ↦ consts y).FactorsThrough
          fun x : torsionPoints L ↦ L.mkQ x := by
        intro y y' h_eq
        have shift_eq (φ : torsionPoints L → ℝ≥0) (hφ : φ ∈ (a • B).sizes v)
            (z : torsionPoints L) : φ (z + y) = φ (z + y') :=
          factorsThrough_mkQ_of_mem_sizes hφ (by simpa using h_eq)
        exact Set.ext fun _ ↦ forall₂_congr fun φ hφ ↦ by simp only [shift_eq φ hφ]
      have h_fin : (Set.range fun y : W ↦ consts y).Finite :=
        finite_range_nsmul_torsion hn h_factors
      have h_mem : ⋂ y : W, consts y ∈ atTop :=
        (sInter_mem h_fin).mpr
          (Set.forall_mem_range.mpr fun y ↦ h_mul.eventually_hasShiftBound h_frequently)
      exact Set.nonempty_iInter.mp (nonempty_of_mem h_mem)
    · -- `c` keeps `W`, so a constant on `W` descends along `c` to twice the degree.
      have h_pos' : IsPosRiemann ((a • B).pullForm (F c) + -(a • B + a • B)) := by
        refine ⟨fun z ↦ ?_⟩
        simpa [riemannForm, action_injective c (hce _), map_eq_zero_iff, action_injective] using
          (h_pos.nsmul ha).riemannForm_pos (F c z)
      exact h_mul.hasShiftBound_of_torsionAction h_ker h_pos'
        (hD ⟨h.torsionAction c y, by simpa [W] using h.map_mem c _ y.property⟩)
  -- A constant valid in all degrees improves to `1`, by `LatticeForm.HasShiftBound.of_doubling` for
  -- the family of all degrees.
  have h_one (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w 1 := by
    exact .of_doubling (fun A ↦ A) (fun _ ↦ w) ⟨C, h_const w⟩
      (fun D hD A ↦ by simpa using hD (A + A)) A
  -- One inequality is general; the other is `mul_le_iSup_of_hasShiftBound` with `w = 0`.
  intro A A' φ ψ hφ hψ
  refine (ciSup_mul_le_ciSup_mul_ciSup (bddAbove_of_mem_sizes hφ)
    (bddAbove_of_mem_sizes hψ)).antisymm (iSup_mul_iSup_le fun x y ↦ ?_)
  simpa using mul_le_iSup_of_hasShiftBound hφ hψ (h_one (y - x - 0) (A + A'))

/-- The multiplicative norm from expanding multiplications. Let `R`, a domain of characteristic zero
and finite over ℤ, act on `V / L` with the hermitian data `h`. Let `p` be a prime with `v p < 1`,
and let `n`, prime to `p`, map the dual lattice of `B` into `L`. Suppose every neighbourhood of `0`
holds a right inverse of `F c` for some `c ∈ R` that is not a unit, is prime to `star c`, divides a
power of `p` and has `v (det (F (star c))) = 1`. Then `V / L` has good reduction at `v` in analytic
form. For any degrees and any sizes φ, ψ of twisted theta functions f, g of those degrees, the sup
norm (on torsion points) of φψ, the size of fg, is the product of the sup norms. -/
lemma _root_.GRHReadable.New.ThetaTori.hasMultiplicativeNorm_of_expanding [CharZero R] {n p : ℕ} (hn : ¬p ∣ n)
    (h_dual : ∀ a ∈ B.dualLattice, n • a ∈ L) (hp : p.Prime) (hv : v p < 1)
    (h_expand : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ (c : R) (k : ℕ),
      (∀ x : V, F c (e x) = x) ∧
      ¬IsUnit c ∧ IsCoprime c (star c) ∧ c ∣ p ^ k ∧
      v (F (star c)).det = 1) :
    HasMultiplicativeNorm v L := by
  -- By `IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound` it is enough to show
  -- `HasShiftBound` with constant `1`, in any degree `A`, for the points `y` killed by `c`. Take
  -- `i ≡ n mod p` with `i • B - A` positive and apply `hasShiftBound_one_of_ker` to `i • B` and a
  -- power of `c`.
  refine h.hasMultiplicativeNorm_of_frequently_hasShiftBound
    (h_expand.mono fun e ⟨c, k, h_inv, h_nonunit, h_cop, h_dvd, h_det⟩ ↦ ?_)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by simp [IsCoprime, hc0] at h_cop
  have hc_inst : NeZero c := ⟨hc_ne⟩
  refine ⟨c, hc_ne, h_inv, fun A y hy ↦ ?_⟩
  obtain ⟨i, hi, hi0, h_pos⟩ : ∃ i : ℕ, i ≡ n [MOD p] ∧ i ≠ 0 ∧ IsPosRiemann (i • B + -A) :=
    ((Nat.frequently_modEq hp.ne_zero n).and_eventually
      (h.isAmpleType.eventually_isPosRiemann_smul_sub A)).exists
  -- `n i` is prime to `p`, hence to `c`; so `c` is a unit of the finite ring `R / n i`, and
  -- `c ^ (j + 1) ≡ 1 mod n i` for some `j`.
  have hpi : ¬p ∣ n * i := hp.not_dvd_mul hn (mt (hi.dvd_iff dvd_rfl).mp hn)
  have h_cop_pow_p : IsCoprime ((p : R) ^ k) ((n * i : ℕ) : R) :=
    (hp.coprime_iff_not_dvd.mpr hpi).cast.pow_left
  have h_cop_ni : IsCoprime c (n * i) := by
    exact_mod_cast h_cop_pow_p.mono h_dvd dvd_rfl
  have h_finite : Finite (R ⧸ span {(n * i : R)}) := finiteQuotientOfFreeOfNeBot _ (by aesop)
  have h_unit : IsUnit (Ideal.Quotient.mk (span {(n * i : R)}) c) :=
    (h_cop_ni.map _).isUnit_of_dvd (by simp)
  obtain ⟨m, hm_pos, h_pow⟩ := h_unit.isOfFinOrder.exists_pow_eq_one
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hm_pos
  obtain ⟨t, ht⟩ : (n * i : R) ∣ c ^ (j + 1) - 1 := mk_span_eq_iff_dvd_sub.mp h_pow
  have h_cop_pow : IsCoprime (c ^ (j + 1)) (star (c ^ (j + 1))) := by simpa using h_cop.pow
  -- A non-unit prime to its conjugate differs from it.
  have h_ne_star : c ^ (j + 1) ≠ star (c ^ (j + 1)) := by
    intro h_eq
    exact h_nonunit (by simpa using h_cop_pow.isUnit_of_dvd h_eq.dvd)
  -- `c ^ (j + 1) - 1` and its conjugate are multiples of `n i`, which maps the dual lattice of
  -- `i • B` into `L`.
  have h_tor (a : V) (ha : a ∈ (i • B).dualLattice) : n • i • a ∈ L :=
    h_dual _ (mem_dualLattice_nsmul.mp ha)
  have h_dual_pow : ∀ a ∈ (i • B).dualLattice, F (c ^ (j + 1)) a - a ∈ L := fun a ha ↦ by
    simpa [eq_add_of_sub_eq ht] using h.map_mem _ _ (h_tor a ha)
  have h_dual_pow_star : ∀ a ∈ (i • B).dualLattice, F (star (c ^ (j + 1))) a - a ∈ L :=
    fun a ha ↦ by simpa [eq_add_of_sub_eq ht] using h.map_mem _ _ (h_tor a ha)
  -- `p ^ k` is a multiple of `c`
  have hy_p : p ^ k • (y : V) ∈ L := by
    obtain ⟨r, hr⟩ := h_dvd
    have h_mem : F ((p ^ k : ℕ) : R) y ∈ L := by grind [action_comm, map_mem]
    simpa only [map_natCast, ContinuousLinearMap.natCast_apply] using h_mem
  have h_det_pow : v (LinearMap.det (F (star (c ^ (j + 1))) : V →ₗ[ℂ] V)) = 1 := by simp [h_det]
  exact (h.nsmul hi0).hasShiftBound_one_of_ker rfl h_dual_pow h_dual_pow_star h_ne_star hp hv
    h_det_pow h_pos (by grind [map_mem]) h_cop_pow hy_p

end New.ThetaTori.IsHermitianAction

/-! ## Good reduction of a theta torus over a good prime -/

section ArcReduction

open _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.Valuation _root_.Valuation _root_.LinearMap _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.IsPrime _root_.Ideal.IsPrime _root_.Valuation.valuationSubring _root_.GRHReadable.New.ThetaTori.PeriodMap

/-- Let `ρ` map `𝓞 E` into the valuation ring of `v`, agreeing with `Φ v₀`, and let the prime of
`𝓞 E` below the maximal ideal of the valuation ring be good for `D`. Then the theta torus `x` has
good reduction for `v` (`New.ThetaTori.HasGoodReduction` for `x.automorphyForm`, `x.multiplier` and
`D.paddedNorm`), and the order of `D.dualTorsion` has valuation `1`. -/
lemma New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one {E : Type} [Field E] [CMBase E]
    {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) {v : Valuation ℂ NNReal}
    {ρ : 𝓞 E →+* v.valuationSubring} (hρ : ∀ c : 𝓞 E, ρ c = Φ v₀ c.val)
    (hw : D.IsGoodAt (Ideal.comap ρ (maximalIdeal v.valuationSubring))) :
    HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm ∧ v (Nat.card D.dualTorsion) =
      1 := by
  -- Apply `hasMultiplicativeNorm_of_expanding` with `c = star a`, where `a` generates a high power
  -- of the second prime `w` that contains `p` and `β - b`, and is large at all complex embeddings.
  obtain ⟨⟨hr, hT⟩, p, b, hp, hp_mem, hb_mem, h_coprime, -, h_second⟩ := hw
  obtain ⟨w, hw_ne, hp_w, hb_w⟩ := h_second
  have v_eq_one {y : 𝓞 E} (hy : y ∉ comap ρ (maximalIdeal v.valuationSubring)) :
      v (Φ v₀ y.val) = 1 := by
    rw [← hρ]
    exact (integers v).one_of_isUnit (of_not_not hy)
  have hvT : v (Nat.card D.dualTorsion) = 1 := by simpa using v_eq_one hT
  have hvr : v D.paddedNorm = 1 := by simpa using v_eq_one hr
  have hvp : v p < 1 := by simpa [v.mem_maximalIdeal_iff] using hp_mem
  have hvβ : v (starRingEnd ℂ (Φ v₀ D.β.val) - b) = 1 := by
    simpa using v_eq_one (notMem_of_isCoprime_of_mem h_coprime hb_mem)
  -- As `w` is maximal and differs from the prime of `ρ`, some `t ∈ w` is a unit at `Φ v₀`.
  obtain ⟨t, ht_w, ht_not⟩ : ∃ t ∈ w.asIdeal, t ∉ comap ρ (maximalIdeal v.valuationSubring) :=
    Set.not_subset.mp fun h_le ↦ hw_ne (w.isMaximal.eq_of_le ne_top' h_le)
  -- The dual lattice lies over `D.dualTorsion`, so multiplying by `Nat.card D.dualTorsion` carries
  -- it into `x.periodLattice`.
  have h_tor : ∀ a ∈ x.automorphyForm.dualLattice, Nat.card D.dualTorsion • a ∈ x.periodLattice :=
    fun a ha ↦
    x.card_nsmul_mem_periodLattice (x.dualLattice_periodLattice.le ha)
  suffices h_norm : HasMultiplicativeNorm v x.periodLattice from
    ⟨{ x.hasGoodReduction_one with
       dual_torsion := ⟨Nat.card D.dualTorsion, hvT, h_tor⟩
       val_eq_one := hvr
       hasMultiplicativeNorm := h_norm }, hvT⟩
  -- Averaging `x.automorphyForm` over multiplication by `i` gives a hermitian form with the same
  -- Riemann form.
  let H : LatticeForm x.periodLattice := (2⁻¹ : ℂ) •
    (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1))
  have hp_ndvd : ¬p ∣ Nat.card D.dualTorsion := fun h_dvd ↦ hT (mem_of_dvd _ h_dvd.natCast hp_mem)
  have h_dual_H : ∀ a ∈ H.dualLattice, Nat.card D.dualTorsion • a ∈ x.periodLattice := fun a ha ↦
    h_tor a (by grind [RealComplexForm.dualLattice, x.riemannForm_smul_add_pullForm])
  have h_herm : IsHermitianAction x.periodLattice H x.intAction D.β :=
    x.isHermitianAction_smul_add_pullForm
  refine hasMultiplicativeNorm_of_expanding h_herm hp_ndvd h_dual_H hp hvp ?_
  -- The inverse of `x.intAction c` is `complexMul` of a small vector, and `complexMul` is
  -- continuous at `0`.
  have h_cont : Continuous x.isPeriodMap.complexMul := by
    simp [continuous_clm_apply]
    fun_prop
  refine (h_cont.tendsto' 0 _ (map_zero _)).frequently
    (Metric.nhds_basis_ball.frequently_iff.mpr fun r hr_pos ↦ ?_)
  obtain ⟨a, ⟨k, ha⟩, ha_unit, ha_large⟩ :
      ∃ a : 𝓞 E, (∃ k : ℕ, w.asIdeal ^ k = span {a}) ∧ ¬IsUnit a ∧ ∀ σ : E →+* ℂ, ‖σ a‖⁻¹ < r :=
    exists_pow_eq_span_inv_lt w.one_lt_q hr_pos
  have ha_ne : a ≠ 0 := by
    intro ha_zero
    exact pow_ne_zero k w.ne_bot (by simpa [ha_zero] using ha)
  have dvd_pow {y : 𝓞 E} (hy : y ∈ w.asIdeal) : a ∣ y ^ k := by
    simpa [ha, mem_span_singleton] using pow_mem_pow hy k
  -- If `w` contains a unit at `σ`, then `a` divides a unit among `v`-integers, so it is a unit.
  have unit_at (σ : E →+* ℂ) {y : 𝓞 E} (hy : y ∈ w.asIdeal) (hvy : v (σ y) = 1) : v (σ a) = 1 := by
    obtain ⟨c, hc⟩ := dvd_pow hy
    have v_le (z : 𝓞 E) : v (σ z) ≤ 1 :=
      (integers (v.comap σ)).mem_of_integral (RingOfIntegers.isIntegral_coe z).tower_top
    have h_prod : 1 ≤ v (σ a) * v (σ c) := by
      simpa [hvy] using (congrArg (fun z : 𝓞 E ↦ v (σ z)) hc).le
    exact eq_one_of_one_le_mul_left (v_le a) (v_le c) h_prod
  have h_star_nonunit : ¬IsUnit (star a) := by simpa using ha_unit
  have h_star_dvd : star a ∣ (p : 𝓞 E) ^ k := by simpa using map_dvd starRingAut (dvd_pow hp_w)
  refine ⟨fun u ↦ (Φ u (star a))⁻¹, by simp [pi_norm_lt_iff, hr_pos, ha_large], star a, k, ?_,
    h_star_nonunit, ?_, h_star_dvd, ?_⟩
  · simp [intAction, ← x.realEquiv.eq_symm_apply, funext_iff, ha_ne]
  · -- `a` divides a power of `β - b`, and `star a` a power of its conjugate.
    have h_star : star a ∣ (star D.β - b) ^ k := by simpa using map_dvd starRingAut (dvd_pow hb_w)
    simpa using (h_coprime.pow.mono (dvd_pow hb_w) h_star).symm
  · -- In the standard form of the action the determinant is a product of powers of `Φ v₀ a` (a unit
    -- by `t`), its conjugate and `Φ u a`, `u ≠ v₀` (units by `β - b`, using `D.emb_beta_eq_of_ne`).
    obtain ⟨ε, hε⟩ := x.exists_std_equiv
    have h_v₀ : v (Φ v₀ a.val) = 1 := unit_at _ ht_w (v_eq_one ht_not)
    have h_conj : v (star (Φ v₀) a.val) = 1 := unit_at _ hb_w (by simpa)
    have h_other u (hu : u ≠ v₀) : v (Φ u a.val) = 1 :=
      unit_at _ hb_w (by simpa [D.emb_beta_eq_of_ne u hu])
    simpa [← det_conj _ ε, det_prodMap, piMap, det_pi, hε, h_v₀,
      Subtype.forall'.mp h_other] using Or.inl h_conj

end ArcReduction
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.ThetaFamilyRigidity
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_betaK _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.Pic end GRHReadable.New.Pic
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta objects of PEL moduli problems, their pull-backs, and rigidity over local rings

The moduli problem for a PEL datum `D : New.PEL E` is studied through one family `New.ThetaFamily`.
An object is rigid if it satisfies a constancy and spanning condition over Noetherian local rings.
Over a local Noetherian ring, rigidity yields a criterion for points in the kernel of the
polarisation to vanish. It also yields the identification of objects related by compatible
homomorphisms.

## Main definitions and results

* `New.ThetaFamily`: an abelian scheme with `𝓞 E`-action, theta coordinates and level points.
* `New.ThetaObject`: a point of the base; its abelian scheme, bundle and level points are
  pull-backs.
* `New.ThetaObject.FullLevelStructure`, `New.ThetaObject.FullLevelStructure.exists_pullback`:
  trivialisations of all torsion, and their pull-back along a local homomorphism to `ℂ`.
* `New.ThetaObject.HasSpanningCoords`: constant functions and spanning coordinates on every
  pull-back to a Noetherian local ring; such an object is called rigid.
* `New.ThetaObject.HasSpanningCoords.eq_zero_of_pairing_eq_zero`: a criterion, in characteristic
  `l`, for a point in the kernel of the polarisation to be zero.
* `New.ThetaObject.HasSpanningCoords.eq_and_comp_toFamily_eq_of_hom`: for two objects with the same
  map `𝓞 E → B`, a homomorphism that respects the action, the pairing and the level points
  identifies them.

Notions from other files:
* `New.PEL.levelTorsion`: the level module: the O_E-submodule of (𝔸_f / Ô)^rank of elements killed
  by the level 𝔑.
* `New.Pic.pairing`: for c in Pic A and T-points x, y of A, the class
  ⟨x, y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in Pic T.
* `New.Variety.IsSectionLift`: a map H⁰(L) → H⁰(L') that is pull-back along f followed by some
  isomorphism f^*L ≅ L'; `New.Variety.IsTranslationLift` is the case of a translation, L' = L.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily`,
`Lib.Cohomology.ProjectiveLine.ConstantLineFormula` and `Lib.Shimura.IntegralModel.UniversalFamily`
for sources.
-/

noncomputable section

/-! ## Theta objects of a family and their pull-backs along base morphisms -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.NumberField _root_.GRHReadable.New.Variety _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.CategoryTheory.Over.OverMorphism _root_.GRHReadable.Matrix _root_.Matrix _root_.AlgebraicGeometry.Spec _root_.GRHReadable.New.Pic

variable {E : Type} [Field E] [CMBase E] (D : PEL E)

variable {D} {S S' Z : Scheme} (b : S' ⟶ S) {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
  {X : ThetaFamily D Z τ} {R : Type} {K : Type} [CommRing R]

/-! ### Objects and their data -/

variable (x : ThetaObject X S) (y : ThetaObject X (Spec ⟨R⟩))

namespace ThetaObject

/-- For the class of the line bundle of an object, `(β - b) ^ k` is adjoint to `(β̄ - b) ^ k`,
where `β̄ = star β`: `⟨(β - b) ^ k • y, z⟩ = ⟨y, (β̄ - b) ^ k • z⟩` for the pairing of the class. -/
lemma pairing_pow_smul_adjoint (b : ℤ) (k : ℕ) {T : Over S} :
    ∀ y z : T ⟶ x.groupScheme,
      x.lineBundle.picClass.pairing ((D.β - b) ^ k • y) z =
        x.lineBundle.picClass.pairing y ((Star.star D.β - b) ^ k • z) := by
  -- The tool is `⟨u + w, z⟩ + ⟨u - w, z⟩ = 2 ⟨u, z⟩`
  -- (`Pic.ParallelogramLaw.pairing_add_add_pairing_sub`). The case `k = 1` follows for all `b` from
  -- the cases `b = 0` and `b = 1`, and the general case by induction on `k`.
  set c : Pic x.groupScheme.left := x.lineBundle.picClass
  have h_par (u w z : T ⟶ x.groupScheme) :
      c.pairing (u + w) z + c.pairing (u - w) z = 2 • c.pairing u z :=
    x.hasClassLaws.left.pairing_add_add_pairing_sub u w z
  -- With `u = 0` the parallelogram law says that the pairing is odd.
  have h_odd (u z : T ⟶ x.groupScheme) : c.pairing (-u) z = -c.pairing u z :=
    eq_neg_of_add_eq_zero_right (by simpa [pairing.eq_1 _ 0] using h_par 0 u z)
  -- The case `k = 1`.
  have h_adjoint (b : ℤ) (y z : T ⟶ x.groupScheme) :
      c.pairing ((D.β - b) • y) z = c.pairing y ((star D.β - b) • z) := by
    -- The defect `F b` satisfies `F (b - 1) + F (b + 1) = 2 F b` by the parallelogram law in each
    -- argument, and vanishes at `b = 0` and `b = 1`; so it vanishes for all `b`.
    let F (b : ℤ) : Pic T.left := c.pairing ((D.β - b) • y) z - c.pairing y ((star D.β - b) • z)
    have h_rec (b : ℤ) : F (b - 1) + F (b + 1) = 2 • F b := by
      have h_step (a : 𝓞 E) (u w : T ⟶ x.groupScheme) :
          c.pairing ((a - (b - 1 : ℤ)) • u) w + c.pairing ((a - (b + 1 : ℤ)) • u) w =
            2 • c.pairing ((a - b) • u) w := by
        rw [← h_par _ u w, Int.cast_sub, Int.cast_add, Int.cast_one]
        congr 2 <;> module
      simp only [F, pairing_comm y, smul_sub, ← h_step]
      abel
    -- at `b = 0` this is the adjointness of `β` and `β̄ = 1 - β`
    have h_law (u v : T ⟶ x.groupScheme) : c.pairing (D.β • u) v = c.pairing u ((1 - D.β) • v) :=
      (x.hasClassLaws.right u v).left
    have h_F0 : F 0 = 0 := by simp [F, D.star_beta, h_law]
    -- at `b = 1` it is the same law with the points exchanged, as the pairing is symmetric and odd
    have h_F1 : F 1 = 0 := by
      simp only [F, Int.cast_one, D.star_beta, sub_sub_cancel_left, ← neg_sub 1 D.β, neg_smul]
      rw [pairing_comm y, h_odd, h_odd, h_law, pairing_comm z, sub_self]
    have h_all (b : ℤ) : F b = 0 := by
      induction b using Polynomial.Chebyshev.induct with
      | zero => exact h_F0
      | one => exact h_F1
      | add_two n h_succ h_n =>
        simpa [add_assoc, one_add_one_eq_two, h_n, h_succ] using h_rec (n + 1)
      | neg_add_one n h_n h_succ => simpa [h_n, h_succ] using h_rec (-n)
    exact sub_eq_zero.mp (h_all b)
  intro y z
  induction k generalizing y z with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ih, h_adjoint, pow_succ', mul_smul]

/-! ### Pull-backs of objects -/

namespace IsPullbackAlong

variable {b x} {x' : ThetaObject X S'} (h : IsPullbackAlong b x' x)

/-- The level points of the pull-back `x'` are the pull-backs of those of `x`. -/
lemma levelPoints_eq_pullSection (l : ↥D.levelTorsion) :
    x'.levelPoints l = h.isGroupBaseChange.pullSection (x.levelPoints l) := by
  -- both lie over the level point of the family, and over `S'`
  refine ext (x'.isGroupBaseChange.isPullback.hom_ext ?_ (by simp))
  simp [↓levelPoints_comp_toFamily, ← h, ← h.comp_toFamily,
    h.isGroupBaseChange.pullSection_comp_assoc]

end IsPullbackAlong

/-! ### Objects over a ring: full structures and logarithms on infinitesimal points -/

variable [IsLocalRing R] {y}

/-- Let the object be over a local ring. Then the translation by an `m`-torsion point of a full
structure lifts to `y.lineBundle.pow m`, the `m`-th power of the line bundle of `y`. -/
lemma FullLevelStructure.exists_isTranslationLift (e : y.FullLevelStructure) {m : ℕ}
    {l : AdelicTorsion E D.Index} (hl : m • l = 0) :
    ∃ Φ : Module.End R ↥((y.lineBundle.pow m).H0 R),
      IsTranslationLift (y.lineBundle.pow m) (e.torsionPoint l) Φ := by
  -- A lift exists iff `⟨l, ·⟩ = 0` for the class of `y.lineBundle.pow m`, which is
  -- `m • [y.lineBundle]`; this pairing is `⟨m • l, ·⟩` for `[y.lineBundle]`.
  simp [exists_isTranslationLift_iff, y.hasClassLaws.left.nsmul_pairing_eq_pairing_nsmul,
    ← comp_nsmul,
    ← map_nsmul, hl, pairing.eq_1]

/-- Let `y` be an object of the family `X` over a local ring `R`, `φ : R → ℂ` a local homomorphism,
and `y'` the pull-back of `y` along `φ` (`h_pb`). A full structure `e` on `y` is an injective
`𝓞 E`-linear map `torsionPoint` from `(𝔸_f / Ô)ⁿ` to the sections of the group scheme that extends
the level points and has the prescribed commutator pairing (`weil_pairing`). The claim is that there
is a full structure `e'` on `y'` whose map is `e.torsionPoint` followed by pulling sections back
along the base change. -/
lemma FullLevelStructure.exists_pullback {φ : R →+* ℂ}
    {y' : ThetaObject X (Spec (CommRingCat.of ℂ))}
    (h_pb : IsPullbackAlong (specMap φ) y' y) [IsLocalHom φ] (e : y.FullLevelStructure) :
    ∃ e' : y'.FullLevelStructure,
      e'.torsionPoint = h_pb.isGroupBaseChange.pullSection ∘ₗ e.torsionPoint := by
  refine ⟨⟨_, ?injective, ?levelPoints_eq, fun ι ↦ ?_⟩, rfl⟩
  case injective =>
    -- A torsion section with vanishing pull-back along `φ` is zero, as its order is a unit of `R`.
    refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ e.injective ?_
    obtain ⟨m, hm, hms⟩ := exists_nsmul_adelicTorsion_eq_zero s
    have h_unit : IsUnit (m : R) := .of_map φ _ (by simpa using hm)
    simpa using eq_zero_of_nsmul_eq_zero_of_comp_eq_zero y.smoothOfRelativeDimension h_unit
      (by simp [← map_nsmul, hms]) (h_pb.isGroupBaseChange.pointEquiv.symm.map_eq_zero_iff.mp hs)
  case levelPoints_eq => simp [h_pb.levelPoints_eq_pullSection, e.levelPoints_eq]
  -- The Weil pairing: the commutator of two lifts of translations on `y'` is the image under `φ` of
  -- that on `y`.
  refine (e.weil_pairing (ι.comp φ)).imp fun ε hε m x z hx hz ↦ ?_
  obtain ⟨c, hc, h_comm⟩ := hε m x z hx hz
  refine ⟨φ c, hc, fun Φ Ψ hΦ hΨ h_lin i ↦ ?_⟩
  obtain ⟨Φ₀, hΦ₀⟩ := e.exists_isTranslationLift hx
  obtain ⟨Ψ₀, hΨ₀⟩ := e.exists_isTranslationLift hz
  -- `P` is the pull-back of sections of `lineBundle ^ m` from `y.groupScheme` to `y'.groupScheme`.
  let P := pullSections φ h_pb.schemeMap.w (h_pb.lineBundle_pow_eq_pull m)
  have hP : IsSectionLift (y'.lineBundle.pow m) (y.lineBundle.pow m) h_pb.schemeMap.left P :=
    isSectionLift_pullSections ..
  -- `Θ' ∘ P` and `P ∘ Θ` lift the same morphism, so they differ by a constant.
  have h_prop {s : 𝟙_ (Over (Spec ⟨R⟩)) ⟶ y.groupScheme}
      {Θ' : Module.End ℂ ((y'.lineBundle.pow m).H0 ℂ)}
      {Θ : Module.End R ((y.lineBundle.pow m).H0 R)}
      (hΘ' : IsTranslationLift (y'.lineBundle.pow m) (h_pb.isGroupBaseChange.pullSection s) Θ')
      (hΘ : IsTranslationLift (y.lineBundle.pow m) s Θ) : ∃ a : ℂ, ∀ σ, Θ' (P σ) = a • P (Θ σ) := by
    have h_comp := hΘ'.comp hP
    rw [h_pb.isGroupBaseChange.translation_comp s] at h_comp
    exact h_comp.exists_eq_smul (hasConstFunctions_of_isPullback .of_id_fst) (hP.comp hΘ)
  obtain ⟨a, ha⟩ := h_prop hΦ hΦ₀
  obtain ⟨b, hb⟩ := h_prop hΨ hΨ₀
  have h_lin₀ : (y.lineBundle.pow m).IsLinearSystem := .pi fun _ ↦ y.isProjEmbedding.isLinearSystem
  have h_coord : P (coordSection h_lin₀ i) = coordSection h_lin i := pullSections_coordSection ..
  -- Both sides are `a * b * φ c` times `P (Ψ₀ (Φ₀ (coordSection h_lin₀ i)))`.
  simp only [← h_coord, ha, hb, map_smul, h_comm Φ₀ Ψ₀ hΦ₀ hΨ₀, map_smulₛₗ]
  module

end ThetaObject

end New

/-! ## Rigid objects; the theta structure of an object over a local ring -/

namespace New.ThetaObject

open _root_.AlgebraicGeometry _root_.GRHReadable.New.Variety

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {R : Type} [CommRing R] (x : ThetaObject X (Spec ⟨R⟩))

/-- On every pull-back of x to a noetherian local ring B, global functions on the abelian scheme are
constant and the coordinate sections of `y.lineBundle` span its H⁰ over B. Such an object is called
rigid. -/
def HasSpanningCoords : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [IsLocalRing B] [IsNoetherianRing B] ⦃y : ThetaObject X (Spec ⟨B⟩)⦄
    ⦃b : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R)⦄,
    y.IsPullbackAlong b x →
    HasConstFunctions y.groupScheme.hom ∧
    Submodule.span B (Set.range (coordSection y.isProjEmbedding.isLinearSystem)) = ⊤

/-- Over a local ring, the linear system of an object is a theta structure for the restriction of
the level points to the group `D.dualTorsion` and the Lagrangian `D.lagrangian ∩ D.dualTorsion`,
with the constants `x.thetaConstants`. -/
lemma isThetaStructure [IsLocalRing R] :
    IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion)
      (AddMonoidHom.comp x.levelPoints (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion))
      x.isProjEmbedding.isLinearSystem x.thetaConstants :=
  (X.theta_law x x.isGroupBaseChange).choose_spec

end New.ThetaObject

/-!
## Consequences of rigidity: the polarisation kernel and compatible maps

Two consequences of rigidity for objects of a family `New.ThetaFamily` of abelian schemes embedded
by theta coordinates, over a local noetherian ring.

For a class `c`, `c.atPoint y` is `y^* c`.
-/

namespace New.ThetaObject.HasSpanningCoords

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.Variety _root_.CategoryTheory.Over _root_.CategoryTheory.Category

variable {E k : Type} {B : Type} [Field E] [CMBase E] {D : PEL E} [Field k]
  {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {x : ThetaObject X (Spec ⟨k⟩)}
  [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

/-- Let `x` be a rigid object (`New.ThetaObject.HasSpanningCoords`) over a field `k` of prime
characteristic `l`: on every pull-back of `x` to a noetherian local ring, the global functions on
the abelian scheme are constant and the coordinates span the sections of the line bundle. Let `w` be
a pull-back of `x` to `S`, and `y` a point of `w.groupScheme` with values in a local noetherian ring
`B`. Suppose that (a) `l ^ m` kills the restriction of `y` to some nonempty affine scheme over
`Spec B`, and (b) `y` is in the kernel of the polarisation: it pairs to zero (`New.Pic.pairing`)
with every point, after any base change. Then `y = 0`. -/
lemma eq_zero_of_pairing_eq_zero (hx : x.HasSpanningCoords) {l : ℕ} [hl : Fact l.Prime] [CharP k l]
    {S : Scheme} {b : S ⟶ Spec (CommRingCat.of k)} {w : ThetaObject X S}
    (hb : w.IsPullbackAlong b x) {t : Spec ⟨B⟩ ⟶ S} (y : Over.mk t ⟶ w.groupScheme) (m : ℕ)
    {C : CommRingCat} (a : Spec C ⟶ Spec ⟨B⟩) [Nontrivial C]
    (h_pow_zero : l ^ m • (homMk a : Over.mk (a ≫ t) ⟶ Over.mk t) ≫ y = 0)
    (h_ker : ∀ ⦃T : Over S⦄ (a : T ⟶ .mk t) (z : T ⟶ w.groupScheme),
      w.lineBundle.picClass.pairing (a ≫ y) z = 0) :
    y = 0 := by
  -- Read `y` as a section `z` of the pull-back `x'` to `B`. By the theta structure the order of
  -- `D.dualTorsion`, which is prime to `l`, kills `z`; so `z` vanishes on `Spec C`, hence
  -- everywhere.
  obtain ⟨x', hp⟩ := w.exists_isPullbackAlong t
  obtain ⟨z, rfl⟩ := (hp.isGroupBaseChange.pointEquiv (T := .mk (𝟙 _))).surjective y
  -- `z` pairs to zero with the universal point, so its translation lifts to `x'.lineBundle`.
  have h_pair : x'.lineBundle.picClass.pairing
      (SemiCartesianMonoidalCategory.toUnit x'.groupScheme ≫ z) (𝟙 x'.groupScheme) = 0 := by
    simpa [hp.lineBundle_eq_pull, Pic.pairing, hp.isGroupBaseChange.atPoint_picClass_pull] using!
      h_ker (homMk _ rfl) hp.schemeMap
  obtain ⟨Φ, hΦ⟩ := exists_isTranslationLift_iff.mpr h_pair
  -- For a rigid theta structure such a section is killed by the order of the index group.
  have h_pb : x'.IsPullbackAlong (t ≫ b) x := by rw [IsPullbackAlong, assoc, hb, hp]
  obtain ⟨h_const, h_span⟩ := hx h_pb
  have h_card : Nat.card D.dualTorsion • z = 0 :=
    x'.isThetaStructure.card_nsmul_eq_zero_of_isTranslationLift h_const h_span x'.isProjEmbedding hΦ
  -- The order of `D.dualTorsion` is a unit in `k`, hence prime to the characteristic `l`.
  have h_not_dvd : ¬l ∣ Nat.card D.dualTorsion :=
    (CharP.isUnit_natCast_iff hl.out).mp x.isThetaStructure.isUnit_card
  -- Both `Nat.card D.dualTorsion` and `l ^ m` kill the value `z₀` of `z` on `Spec C`.
  let z₀ : Over.mk a ⟶ x'.groupScheme := SemiCartesianMonoidalCategory.toUnit (Over.mk a) ≫ z
  have h_card_fibre : Nat.card D.dualTorsion • z₀ = 0 := by simp [z₀, ← comp_nsmul, h_card]
  have h_pow_fibre : l ^ m • z₀ = 0 := by
    apply hp.isGroupBaseChange.pointEquiv.injective
    -- closes with `h_pow_zero`, once simp has put the goal in its form
    simpa [z₀]
  have h_fibre : z₀ = 0 :=
    (nsmul_eq_zero_iff_of_coprime (hl.out.coprime_pow_of_not_dvd h_not_dvd)).mp
      ⟨h_card_fibre, h_pow_fibre⟩
  -- A section of invertible order that vanishes on a nonempty affine scheme is zero.
  exact EmbeddingLike.map_eq_zero_iff.mpr <| eq_zero_of_nsmul_eq_zero_of_comp_eq_zero
    x'.smoothOfRelativeDimension x'.isThetaStructure.isUnit_card h_card h_fibre

/-- Rigidity. Let x be a rigid object (`New.ThetaObject.HasSpanningCoords`) over the field k, x₁ its
pull-back along b to a local noetherian ring B, and x₂ another object over B. Let j : x₁ → x₂ be an
O_E-linear homomorphism of the group schemes that respects the maps from O_E (`h_baseHom`), the
pairings of the line bundles (`h_pairing`) and the level points (`h_levelPoints`). Then x₁ = x₂, and
j commutes with the projections to the family. -/
lemma eq_and_comp_toFamily_eq_of_hom (hx : x.HasSpanningCoords) {x₁ x₂ : ThetaObject X (Spec ⟨B⟩)}
    {b : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)} (hb : x₁.IsPullbackAlong b x)
    (h_baseHom : x₁.baseHom = x₂.baseHom) (j : x₁.groupScheme ⟶ x₂.groupScheme)
    [h_linear_j : IsLinear j]
    (h_pairing : ∀ ⦃T : Over (Spec (CommRingCat.of B))⦄ (y z : T ⟶ x₁.groupScheme),
      x₁.lineBundle.picClass.pairing y z = x₂.lineBundle.picClass.pairing (y ≫ j) (z ≫ j))
    (h_levelPoints : ∀ l : ↥D.levelTorsion, x₁.levelPoints l ≫ j = x₂.levelPoints l) :
    x₁ = x₂ ∧ j.left ≫ x₂.toFamily.left = x₁.toFamily.left := by
  -- The pairing determines the class `c` of the line bundle (`y^* c = ⟨β y, y⟩ + 0^* c`), `j`
  -- respects the pairing and `D.β`, and `0^* c = 0` over a local ring.
  have h_cls :
      x₁.lineBundle.picClass.atPoint (𝟙 x₁.groupScheme) = x₂.lineBundle.picClass.atPoint j :=
    calc
      _ = x₁.lineBundle.picClass.pairing (D.β • 𝟙 x₁.groupScheme) (𝟙 x₁.groupScheme) +
          x₁.lineBundle.picClass.atPoint 0 :=
        (x₁.hasClassLaws.right 0 (𝟙 _)).right
      _ = x₂.lineBundle.picClass.pairing (D.β • j) j + x₂.lineBundle.picClass.atPoint 0 := by
        simp [h_pairing]
      _ = _ := (x₂.hasClassLaws.right 0 j).right.symm
  -- So rigidity of theta structures identifies the bundles with their coordinates.
  obtain ⟨h_const, h_span⟩ := hx hb
  have h_pull : x₂.lineBundle.pull j.left = x₁.lineBundle :=
    x₁.isThetaStructure.pull_eq_of_picClass_eq h_const h_span x₂.isThetaStructure
      D.odd_card j (fun _ ↦ h_levelPoints _) h_cls
  -- A point of the base is determined by `baseHom` and the coordinates of the level points.
  have h_base : x₁ = x₂ := by
    have h_base_pt : x₁ ≫ τ = x₂ ≫ τ := by simpa [baseHom, specMap] using congrArg specMap h_baseHom
    refine X.eq_of_level_coords_eq _ _ h_base_pt fun l ↦ ?_
    simp [← levelPoints_comp_toFamily, ← h_levelPoints l, ← lineBundle.eq_1, h_pull]
  exact ⟨h_base, X.embeds.ext h_pull (by aesop)⟩

end New.ThetaObject.HasSpanningCoords

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AppellHumbert
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence in Appell–Humbert: projective embeddings are given by theta functions

The existence half of the Appell–Humbert theorem, for a projective embedding N of a uniformised
group A(ℂ) = V/L whose class satisfies the parallelogram law.

* `New.Uniformisation.appell_humbert`: the coordinates of N are theta functions for some
  Appell–Humbert data (L, B, χ) with positive Riemann form.
* `New.exists_analyticAt_double_eq`, `New.exists_extension_double`, `New.induction_on_double`: the
  doubling equation near 0, and its continuation to the whole space by halving.

Idea: the parallelogram law gives a frame on A × A, and its values define a function c. After
multiplying c by exp q(z, z) for a suitable quadratic form q, the doubling equation
σ(2z) = σ(z)⁴c(z) is solved near 0 and continued to V by halving. Then σ trivialises the pullback of
N.

`New.Uniformisation` A V is a surjective homomorphism e = `u.expMap` : V → A(ℂ), holomorphic and
immersive, with kernel the lattice L = `u.lattice`. `New.HasThetaCoords` says that θ(z) gives
homogeneous coordinates of e(z), each θ_i a theta function of type (B, χ): entire, with
θ_i(z + l) = χ(l)·exp(B l z + B l l / 2)·θ_i(z) for l in L.

Notions from other files:
* `New.atGeneric`: For a family s of sections of A over Spec O, O a valuation ring of ℂ, the complex
  point of A given by s(z) at the generic point.
* `New.LineBundle.IsHomogeneousCoords`: v is a vector of homogeneous coordinates of the point t for
  L: t lands in U_j exactly when v_j is a unit, and then g_jk(t) = v_k/v_j.
* `New.IsAppellHumbert`: Re B is symmetric, and on L one has |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi
  E(m, l)), E the Riemann form of B.
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.Pic.ParallelogramLaw`: The parallelogram law for a class c in Pic A:
  (x+y)^*c + (x−y)^*c + 2·0^*c = 2(x^*c + y^*c) in Pic T for all T-points x, y of A and all
  S-schemes T.

## Relation to the literature

Known result: Appell–Humbert theorem, a step in the complex uniformisation of PEL abelian varieties.
For a given uniformisation, this file proves the existence half, for a very ample class obeying the
parallelogram law. Source: J. S. Milne, Introduction to Shimura Varieties (2005/2017), Theorem 8.17
and Lemma 5.12; R. Kottwitz, Points on some Shimura varieties over finite fields, J. AMS 5 (1992)
§8; G. Shimura, On analytic families of polarized abelian varieties and automorphic functions, Ann.
Math. 78 (1963); A. Borel, Some finiteness properties of adele groups over number fields, Publ. IHES
16 (1963); D. Mumford, Abelian Varieties §§1–2; L. Breen, Fonctions thêta et théorème du cube, LNM
980 (1983).
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.CartesianMonoidalCategory _root_.Complex _root_.CategoryTheory.Over _root_.GRHReadable.New _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn _root_.NormedAddGroup

/-- The existence half of the Appell–Humbert theorem. Let e : V → A(ℂ) be a uniformisation with
kernel L, and N a linear system that embeds A, whose class satisfies the parallelogram law
`New.Pic.ParallelogramLaw`. Then there are Appell–Humbert data (L, B, χ) with positive Riemann form
and theta functions θ_i of type (B, χ) such that θ(z) is a vector of homogeneous coordinates of e(z)
for N, for all z in V. -/
lemma New.Uniformisation.appell_humbert {A : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    [AddObj A] {ι V : Type} [Finite ι] [FinComplexSpace V] (u : Uniformisation (O := ℂ) A V)
    {N : LineBundle A.left ι} (hN : IsProjEmbedding (ι := ι) N A.hom)
    (h_par : N.picClass.ParallelogramLaw) :
    ∃ (B : ThetaTori.LatticeForm u.lattice) (χ : V → ℂ) (θ : V → ι → ℂ),
      HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ ∧ IsPosRiemann B := by
  -- The parallelogram law trivialises a bundle `X` on `A × A`, with values `C`. From it we build
  -- a trivialisation `σ` of the pullback of `N` to `V` whose factor of automorphy is given by
  -- Appell–Humbert data, and let `θ z` be `σ z` times the homogeneous coordinates of `e z` in the
  -- chart `J (e z)`. Positivity of the Riemann form follows for any theta coordinates.
  suffices h_coords : ∃ (B : ThetaTori.LatticeForm u.lattice) (χ : V → ℂ) (θ : V → ι → ℂ),
      HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ by
    obtain ⟨B, χ, θ, h_theta⟩ := h_coords
    exact ⟨B, χ, θ, h_theta, u.isPosRiemann_of_hasThetaCoords hN h_theta⟩
  obtain ⟨e, L, -, hL, h_imm, -⟩ := u
  dsimp at h_imm ⊢
  replace hL : ∀ l ∈ L, e l = 0 := fun l ↦ (hL l).1
  have h_hol (z : V) : HolomorphicAt (fun x : V ↦ (e x).1) z := (h_imm z).1
  -- `X = (p^* N ⊗ s^* N)² ⊗ ((p + s)^* N ⊗ (p - s)^* N)⁻¹` for the two projections `p`, `s`; by the
  -- parallelogram law it has a frame `w`, a section without zero.
  let p := fst A A
  let s := snd A A
  let X := (((N.pull p.1).mul (N.pull s.1)).pow 2).mul
    ((N.pull (p + s).1).mul (N.pull (p - s).1)).inv
  have ⟨w, (hw : X.IsFrame w)⟩ := picClass_eq_iff.1 (by simpa using! (h_par p s).symm)
  -- A chart `J x` of `N` at each point; `Φ x y` changes from the chart at `y` to the chart at `x`.
  have h_cover (x : ComplexPoint A) : ∃ i : ι, LandsIn x.1 (N.opens i) := N.exists_landsIn x.1
  choose J hJ using h_cover
  have h_lifts {x : ComplexPoint A} :
      N.IsHomogeneousCoords x.1 fun j ↦ N.transition (J x) j (.of ℂ) x.1 :=
    hN.isLinearSystem.isHomogeneousCoords_transition (hJ x)
  have h_in {x y : ComplexPoint A} :
      LandsIn (lift x y).1 (X.opens (fun _ ↦ (J x, J y), J (x + y), J (x - y))) := by
    simp +zetaDelta [AddMonObj.comp_add, AddGrpObj.comp_sub, *, pow, ← comp_left, -lift_left,
      -fst_left, -snd_left]
  let Φ (x y : ComplexPoint A) : ℂ := N.transition (J y) (J x) (.of ℂ) y.1
  have Φ_self (x : ComplexPoint A) : Φ x x = 1 := N.transition_self _ _ _ (hJ _)
  have Φ_ne (z : V) : ∀ᶠ w : V in nhds z, Φ (e z) (e w) ≠ 0 :=
    (h_hol z (isRegularOn_ofSection 0) (hJ _)).1.mono (by simp [Φ, h_lifts _])
  have h_coord (j : ι) (z : V) :
      AnalyticAt ℂ (fun w : V ↦ N.transition (J (e w)) j (.of ℂ) (e w).1 / Φ (e z) (e w)) z :=
    (h_hol z (hN.isLinearSystem.isRegularOn_transition ..) (hJ _)).2.congr
      ((Φ_ne z).mono fun _ h ↦ ((h_lifts _).2 j h.isUnit).trans (by simp [Φ, fieldEq]))
  -- `C x y` is the value of the frame at `(x, y)`; in the fixed charts at `(a, b)` it is analytic.
  choose C hC using fun x y : ComplexPoint A ↦ hw.2 _ _ _ (h_in (x := x) (y := y))
  have C_an (a b : V) : AnalyticAt ℂ (fun (x, y) ↦
      C (e x) (e y) / C 0 0 * Φ (e (a - b)) (e (x - y)) * Φ (e (a + b)) (e (x + y)) /
        (Φ (e a) (e x) * Φ (e b) (e y)) ^ 2) (a, b) := by
    have h_pair : HolomorphicAt (fun u : V × V ↦ (lift (e u.1) (e u.2)).1) (a, b) :=
      ((h_hol _).comp analyticAt_fst).lift hN ((h_hol _).comp analyticAt_snd)
    obtain ⟨h_near, h_an⟩ := h_pair (hw.1.1 _) h_in
    refine (h_an.div_const (c := C 0 0)).congr (h_near.mono fun z hz ↦ ?_)
    refine (congrArg (· / (C 0 0 : ℂ)) (hw.1.2 _ _ _ _ hz h_in)).trans ?_
    -- the change of charts for `X` is the stated quotient of the changes of charts `Φ` for `N`
    have hz_charts :
        (LandsIn (e z.1).1 (N.opens (J (e a))) ∧ LandsIn (e z.2).1 (N.opens (J (e b)))) ∧
        LandsIn (e z.1 + e z.2).1 (N.opens (J (e a + e b))) ∧
        LandsIn (e z.1 - e z.2).1 (N.opens (J (e a - e b))) := by
      simpa +zetaDelta [AddMonObj.comp_add, AddGrpObj.comp_sub, pow, ← comp_left, -lift_left,
        -fst_left, -snd_left] using hz
    simp +zetaDelta [eq_inv_of_mul_eq_one_left
        ((N.transition_trans _ _ _ _ _ _ (hJ _) _).trans (N.transition_self ..)),
      AddMonObj.comp_add, AddGrpObj.comp_sub, *, pow, ← comp_left, fieldEq, -lift_left, -fst_left,
      -snd_left]
  -- This gives a trivialisation `σ` whose factor of automorphy comes from Appell–Humbert data.
  obtain ⟨σ, B, σ_ne, σ_an, σ_add, h_data⟩ :=
    exists_isAppellHumbert_of_analyticAt (C := fun x y ↦ C x y / C 0 0) hL Φ_self Φ_ne
      (h_coord (J (e 0))) (by simp) (by simp) C_an
  let χ (l : V) : ℂ := σ l / σ 0 / exp (B l l / 2)
  let θ (z : V) : ι → ℂ := σ z • fun j ↦ N.transition (J (e z)) j (.of ℂ) (e z).1
  have θ_mem (j : ι) : (θ · j) ∈ RealComplexForm.thetaSpace (L := L) χ B := by
    refine ⟨fun z ↦ (((σ_an z).mul (h_coord j z)).congr ((Φ_ne z).mono ?_)).differentiableAt,
      fun l hl z ↦ ?_⟩
    · simp +contextual [θ, fieldEq]
    · simp [θ, χ, σ_add l hl, hL l hl, exp_add, fieldEq]
  exact ⟨B, χ, θ, hN.isLinearSystem, h_data, θ_mem, fun z ↦ h_lifts.smul (σ_ne z).isUnit⟩
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.BallModel
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Period signatures, analytic families of theta tori and the ball chart of moduli points

Φ v denotes the embedding E → ℂ that the CM type chooses at the infinite place v, and v₀ is the base
infinite place fixed by `New.CMBase`. Theta tori that vary analytically with a parameter b in a
domain of ℂⁿ⁻¹, all uniformised by one fixed space V, form analytic families. Near each b₀, their
theta coordinates become analytic after a common factor c(b) ≠ 0. For a fixed frame, the positive
lines form a ball, and the moduli points with this frame are the points of a single analytic family
over that ball.

## Main definitions and results

* `New.ThetaTori.PeriodMap.isSignedFrameFor`: the sign condition on the matrix of a polarised period
  map.
* `New.Variety.AnalyticFamily`: a family of theta tori, with periods Q_b analytic in b and with
  B(Q_b ·, ·) independent of b.
* `New.Variety.AnalyticFamily.exists_analytic_thetaCoord`: near b₀, after a common factor c(b) ≠ 0,
  the theta coordinates are analytic in (b, z).
* `New.Variety.positiveBall`, `New.Variety.exists_ball_chart`: the positive lines, in coordinates
  ℂ × ℂ^(n−1); the set is star-convex, hence connected.
* `New.Variety.ballPeriod`: an explicit period map (E ⊗ ℝ)ⁿ → `New.Variety.BallFibre`, affine in the
  point.
* `New.Variety.exists_analyticFamily_positiveBall`: the ball carries an analytic family
  `New.Variety.AnalyticFamily` with these periods and the reflections `New.Variety.formReflection`.
* `New.Variety.IsBallFamily`, `New.Variety.exists_isBallFamily`: the points with the frame of a
  given point o are the points `New.Variety.AnalyticFamily.ballPoint` of one analytic family. An
  isomorphism z in GL_n(E) from a translate o·(g, α) to o acts on the parameters near 0 by a linear
  map K, and its local term, a complex polynomial p (`New.Variety.localTerm`), satisfies
  p(t) = p(0)·det(1 − tK) for all t in ℂ.

Notions from other files:
* `New.Variety.IsSignedFrameFor` g ℓ β: the adelic matrix `g` is a frame for the matrix `β` over E,
  the matrix `β.map (Φ w)` is positive definite for every infinite place `w ≠ v₀`, and
  `β.map (Φ v₀) * ℓ` is positive definite.
* `New.Variety.IsPeriodMap` ℓ Q: Q carries iℓ at v₀ and i at the other places to multiplication by
  i.
* `New.Variety.BallBase`: The complex vector space ℂ^(n−1), which contains the parameter domains of
  the families of periods.
* `New.Variety.RealVectors`: The space (E ⊗ ℝ)ⁿ, written as n-tuples of elements of the product of
  copies of ℂ over the infinite places of E.
* `New.Variety.BallFibre`: The complex space (ℂ × ℂ^(n−1)) × ∏_{v ≠ v₀} ℂⁿ, the common target of the
  period maps of a family.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The signature of the hermitian matrix of a polarised period map

The matrix `β` over `E` of a polarised period map (`New.ThetaTori.PeriodMap`) for the frame `g` and
the complex matrix `ℓ` satisfies the sign condition `New.Variety.IsSignedFrameFor g ℓ`.
-/

/-!
## Analytic families of theta tori and analytic theta coordinates

A theta torus (`New.ThetaTori.ThetaTorus`) has a period map Q onto V, a form B and lattices
`New.ThetaTori.PeriodMap.latticeOver` S. Its theta functions for the lattice over S = `D.lagrangian`
are the multiples of one function, chosen for each b with no regularity in b, and
`New.ThetaTori.PeriodMap.thetaCoord` lists its normalised translates by t ∈ T. The factor c(b)
replaces the chosen function by a Poincaré series (`New.IsAppellHumbert.poincareSeries`), which does
depend analytically on b.
-/

namespace New.Variety

open _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.ThetaTori.PeriodMap _root_.GRHReadable.New.IsAppellHumbert

variable {E : Type} [Field E] [CMBase E] {D : PEL E}

attribute [local fun_prop] analyticAt_fst analyticAt_snd ContinuousLinearMap.analyticAt

/-- Let `c b • φ b` be a family of functions whose value at `(b, z)` is analytic in `(b, z)` at
`(b₀, w)` and nonzero there. Then `c b` is a unit for all `b` near `b₀`. -/
lemma eventually_isUnit_of_analyticAt_of_apply_ne_zero {c : BallBase D.Index → ℂ}
    {φ : BallBase D.Index → BallFibre E D.Index → ℂ} {b₀ : BallBase D.Index}
    {w : BallFibre E D.Index}
    (h_an : AnalyticAt ℂ (fun p : BallBase D.Index × BallFibre E D.Index ↦ (c p.1 • φ p.1) p.2)
      (b₀, w))
    (h_ne : (c b₀ • φ b₀) w ≠ 0) :
    ∀ᶠ b : BallBase D.Index in nhds b₀, IsUnit (c b) := by
  -- The value at `w` is continuous in `b`, so it stays nonzero near `b₀`.
  have h_near : ∀ᶠ b : BallBase D.Index in nhds b₀, (c b • φ b) w ≠ 0 :=
    h_an.curry_left.continuousAt.eventually_ne h_ne
  exact h_near.mono fun b hb ↦ (left_ne_zero_of_smul hb).isUnit

end New.Variety

/-!
## The ball chart of moduli points with a given frame

A point `New.Variety.ModuliPoint` is a triple (x, ℓ, P): an adelic frame x, a line in ℂⁿ, recorded
as the reflection ℓ that fixes it, and vectors P_i in (E ⊗ ℝ)ⁿ. For fixed x the frame determines a
form β, and the lines that occur are those positive for H = Φ_{v₀}(β); they form a ball in ℂ^(n−1).
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.AuxiliaryPrimes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auxiliary primes, anticyclotomic characters, slopes and ties

The setting is a CM field `E` and anticyclotomic characters of `Gal(Ω/E)` with values in `ℤ/q`. The
file defines data at auxiliary primes and sets of auxiliary primes. Chebotarev's theorem yields
auxiliary primes carrying such data.

## Main definitions and results

* `New.IsAuxPrimeDataAt`: a prime `P ≠ P̄` of norm `≡ 1 mod q` outside `T`, with a Frobenius
  element, a generator of tame inertia and a character to `ℤ/q` that comes from an idele class
  character of level `P` (`New.IsFromU1`).
* `New.IsAuxiliary`: finite sets of primes of prime norm, disjoint from their conjugates, with
  neither the primes nor their conjugates in `S`.
* `New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots`: a Galois character that sends the tame
  generator above a prime `P` to the generator `1 ∈ ℤ/q` and comes from an idele class character of
  level `P`.
* `New.Selmer.exists_isAuxPrimeDataAt`: an auxiliary prime `P` of `E` of prime norm with data
  `New.Selmer.AuxPrimeData`. These include a Frobenius element close to a given element of the
  normal closure of the inertia groups at the places of a finite set `R` outside `S ∪ S̄` and not
  above `ℓ`, and a character of `Gal(Ω/E)` to `ℤ/ℓ^N` that is trivial at this Frobenius element. The
  data satisfy `New.IsAuxPrimeDataAt` for every `T` contained in `S ∪ {v ∣ ℓ}`.
* `New.Selmer.IsTiedPrimes`: a set `J` of auxiliary primes with their data (place, tame generator
  `γ = tameGenerator`, Frobenius `φ = frob`, character, slopes) and a first prime `P₀`.
* `New.Selmer.tieRelations`: the relations `z γ = s • z φ` imposed on cocycles at the primes of `J`
  and their conjugates.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver.tameGenerator`: a chosen generator of tame inertia at a place above `w`, as an
  element of the inertia group.
* `New.idOrConjInv`: `g` if `b` is true, and `g^{-c} = (conjGal g)⁻¹` if `b` is false.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` and `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

/-!
## Auxiliary prime data and auxiliary sets of primes
-/

namespace New

/-- The data at an auxiliary prime of a CM field `E` inside `Ω`, the algebraic closure of `ℚ`: a
place `place` of `Ω`, two elements `tameGenerator` and `frob` of `Gal(Ω/E)`, and a homomorphism
`character` from `Gal(Ω/E)` to `ℤ/q`. -/
structure Selmer.AuxPrimeData (E : Type*) [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] (q : ℕ) where
  /-- A place of `Ω`, meant to lie over the auxiliary prime. -/
  place : ClosurePlace
  /-- The element meant to be the tame generator of inertia at `place`. -/
  tameGenerator : Gal(Ω/E)
  /-- The element meant to be a Frobenius at `place`. -/
  frob : Gal(Ω/E)
  /-- The character to `ℤ / q` attached to the prime. -/
  character : Gal(Ω/E) →* Multiplicative (ZMod q)

end New

/-!
## An anticyclotomic character ramified at a new prime with prescribed Frobenius

`P` comes from Chebotarev's theorem so that, for a suitable finite set `T` of places, all `T`-units
are `ℓ^N`-th powers modulo `P`. The discrete logarithm at `P` then descends to idele classes.
-/

/-!
## Auxiliary primes with slopes, and ties

Statements about a prime and its conjugate are indexed by `b : Bool` through `New.idOrConjInv`.

* `New.Selmer.pointChar`: the character `g ↦ ∏ j, y j ^ h j g` for `q`-th roots of unity `y j`.
-/

end
end GRHReadable
end


