-- Prove2me | Definitions.hex_64.hex_d1.Def_GRHReadableT102
-- name    : GRHReadableT102
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:32:00.708742+00:00
-- url     : https://prove2.me/theorems/64d16f42-c2a9-5305-8a66-1693ac4a5ad6
-- title:
--   Definitions bundle GRHReadableT102 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 26 declarations of that development: 1 definition, 1 instance and 24 theorems. The definitions and types are `GRHReadable.New.Variety.projSpace.stdChart`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.PointClass.ProjectiveNonvanishing`, `Lib.Cohomology.PointClass.ProjectiveSpace`, `Lib.General.NumberTheory.GaussValuation`, `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.HodgeTate.Map`, `Lib.PadicComparison.Primitive.ComparisonTheorem`, `Lib.PadicComparison.Primitive.Periods`, `Lib.Shimura.HeckeTower.HeckeData`, `Lib.Shimura.Transfer.MarkedPairs`.
--
--   **Imports.** It imports the bundles `GRHReadableT077`, `GRHReadableT084`, `GRHReadableT085`, `GRHReadableT086` and `GRHReadableT087` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT119`, `GRHReadableT120` and `GRHReadableT121`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_7a.hex_66.Def_GRHReadableT084
import Definitions.hex_1e.hex_53.Def_GRHReadableT085
import Definitions.hex_81.hex_8f.Def_GRHReadableT086
import Definitions.hex_08.hex_9d.Def_GRHReadableT087

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCategory _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Projective space as a functor, and injective pull-back along Noether normalisation

Projective space `ℙ^d` over a field `k` is defined as a functor on `k`-algebras. It is the test
variety on which the Hodge–Tate map is shown not to kill the class of a point.

## Main definitions and results

* `New.Variety.projSpace`: `A ↦` unimodular vectors in `A ^ (d + 1)` modulo units of `A`.
* `New.Variety.projSpace.stdChart`, `New.Variety.projSpace.hasAtlas`: the `d + 1` standard charts
  form an atlas.
* `New.Variety.projSpace.lineProductMap`: a map `ℙ^d × ℙ¹ → ℙ^(d+1)`, used for induction on the
  dimension; `New.Variety.projSpace.isUnit_mul_sum_of_mul_eq_zero` and
  `New.Variety.projSpace.exists_eq_map_affinePoint_of_mul_eq_zero` describe the points where all
  its coordinates but the first vanish.
* `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective`: pull-back along the
  projection to `ℙ^d` of a subfunctor of `Y × ℙ^d` that contains the graph of a Noether
  normalisation is injective on cohomology of `p`-adic tests.

Notions from other files:
* `New.Variety.unimodular`: the subfunctor of affine `d`-space of vectors whose entries generate
  the unit ideal.
* `New.Variety.IsCoordsWithUnit L x v`: `v` is a vector of homogeneous coordinates, for the line
  bundle `L`, of the point `x` of `Y`, and some entry of `v` is a unit.
* `New.Variety.CutsOutLocus.IsHomogeneousSolution k g v`: every homogeneous polynomial over `k` that
  vanishes at `g` vanishes at `v`.
* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the values at `g` of the linear forms
  `Λ 0, …, Λ d` satisfy no non-zero homogeneous relation, and the cone of `g` is integral over them.
* `New.Variety.IsTest`: a test ring: reduced, absolutely integrally closed, and any `a`, `b`
  admit an idempotent `e` with `a ∣ e * b` and `b ∣ (1 - e) * a`.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

/-! ## Projective space as a functor, standard charts and a product map -/

section ProjectiveSpace

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.Fin _root_.GRHReadable.Ideal _root_.Ideal _root_.IsLocalRing _root_.MvPolynomial _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.Set _root_.Set

variable (k : Type) [Field k] (d : ℕ)

/-! ### Points of projective space -/

namespace New.Variety.projSpace

variable {k d} {A : CommAlg k} {v w : Fin (d + 1) → A} (i : Fin (d + 1))

/-- For unimodular vectors `v` and `w` in `A ^ (d + 1)`, the points `[v]` and `[w]` of projective
`d`-space are equal iff `v a * w b = w a * v b` for all indices `a` and `b`. In other words, all
2 × 2 minors of the matrix with rows `v` and `w` vanish. -/
lemma mk_eq_mk_iff_cross_mul {hv : span (Set.range v) = ⊤} {hw : span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∀ a b : Fin (d + 1), v a * w b = w a * v b := by
  rw [mk_eq_mk_iff_exists_unit]
  refine ⟨fun ⟨u, hu⟩ a b ↦ ?_, fun h_minor ↦ ?_⟩
  · simp [← hu, Units.smul_def, mul_assoc, mul_left_comm]
  · -- Write `1 = ∑ i, a i * v i`; the factor of proportionality is `c = ∑ i, a i * w i`.
    obtain ⟨a, ha⟩ : ∃ a : Fin (d + 1) → A, ∑ i, a i * v i = 1 :=
      mem_span_range_iff_exists_fun.mp ((eq_top_iff_one _).mp hv)
    set c : A := ∑ i, a i * w i with hc
    have h_prop (l : Fin (d + 1)) : c * v l = w l :=
      calc c * v l = (∑ i, a i * v i) * w l := by simp only [hc, Finset.sum_mul, mul_assoc, h_minor]
        _ = w l := by rw [ha, one_mul]
    -- `c` divides every entry of the unimodular vector `w`, so it is a unit.
    have h_le : span (Set.range w) ≤ span {c} :=
      span_le.mpr (range_subset_iff.mpr fun l ↦ mem_span_singleton.mpr (Dvd.intro _ (h_prop l)))
    have hc_unit : IsUnit c := span_singleton_eq_top.mp (eq_top_mono h_le hw)
    exact ⟨hc_unit.unit, funext h_prop⟩

/-- The point `[v]` lies in the image of the `i`-th standard chart iff `v i` is a unit. The chart
is the point over the polynomial ring with coordinate `1` in place `i` and the variables in
the other places. -/
lemma mk_mem_stdChart_iff {hv : span (Set.range v) = ⊤} :
    mk v hv ∈ Subfunctor.range (pointMap (affinePoint (A := of k (MvPolynomial (Fin d) k)) i X)) A ↔
      IsUnit (v i) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · -- A point of the chart has a representative with `i`-th entry `1`, and `v` is `u` times it.
    obtain ⟨u, hu⟩ :
        ∃ u : Aˣ, u • (φ.down.hom ∘ (i.insertNth 1 X : Fin (d + 1) → MvPolynomial (Fin d) k)) = v :=
      mk_eq_mk_iff_exists_unit.mp hφ
    have h_vi : v i = u := by simp [← hu, Units.smul_def]
    simp [h_vi]
  · -- If `v i = u` is a unit, the affine coordinates are the other entries divided by `u`.
    let φ : of k (MvPolynomial (Fin d) k) ⟶ A := ofHom (aeval (u⁻¹ • v ∘ i.succAbove))
    refine ⟨⟨φ⟩, mk_eq_mk_iff_exists_unit.mpr ⟨u, ?_⟩⟩
    simp [φ, i.forall_iff_succAbove, ← hu, Units.smul_def, _root_.funext_iff]

/-! ### The map `ℙ^d × ℙ¹ → ℙ^(d+1)` -/

variable (k d)

/-- For `i : Fin (d + 1)`, the standard chart of projective `d`-space where the `i`-th coordinate is
invertible, on the polynomial ring in `d` variables. The chart point is `affinePoint i X` with
coordinates `X`. It is injective on points, and its image is open: the locus where the `i`-th
coordinate is a unit. -/
def stdChart : EtaleChart d (projSpace k d) where
  coordRing := of k (MvPolynomial (Fin d) k)
  point := affinePoint i X
  coordinate := X
  etale := by simpa using .containsIdentities _
  injective A φ ψ h := by
    -- The `i`-th coordinate is `1`, so the minors that involve it compare the other coordinates.
    ext j
    simpa using mk_eq_mk_iff_cross_mul.1 h (i.succAbove j) i
  isOpenSubfunctor A := by
    -- The chart is the locus where the `i`-th coordinate is a unit.
    rintro ⟨v⟩
    exact ⟨span {v.1.down i}, fun B φ ↦ (mk_mem_stdChart_iff i).trans (by simp [map_span])⟩

/-- Projective `d`-space has an atlas of dimension `d`: finitely many charts whose images contain
every field-valued point, and for any two points an ideal whose vanishing locus is where they agree.
The standard charts `New.Variety.projSpace.stdChart` contain every field-valued point. Two points
`[v]` and `[w]` agree exactly where all `v a * w b - w a * v b` vanish, so the space is
separated. -/
instance hasAtlas : HasAtlas d (projSpace k d) where
  exists_finite_charts := by
    -- Over a field some coordinate of a unimodular vector is a unit.
    refine ⟨d + 1, stdChart k d, fun K hK ↦ ?_⟩
    let fieldK : Field K := hK.toField
    rintro ⟨⟨⟨v⟩, hv⟩⟩
    exact (exists_isUnit_of_span_eq_top hv).imp fun i ↦ (mk_mem_stdChart_iff i).mpr
  exists_ideal := by
    -- Two points agree where the 2 × 2 minors of their representatives vanish.
    rintro A ⟨⟨⟨v⟩, hv⟩⟩ ⟨⟨⟨w⟩, hw⟩⟩
    refine ⟨⨆ (a) (b), span {v a * w b - w a * v b}, fun B φ ↦ mk_eq_mk_iff_cross_mul.trans ?_⟩
    simp [iSup_le_iff, span_le, RingHom.mem_ker, sub_eq_zero]

end New.Variety.projSpace

end ProjectiveSpace

/-!
## Injectivity of pull-back along a Noether normalisation

The proof of `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective` is a transfer
argument (`New.Variety.exists_transfer_map`) over the Galois hull
`New.Variety.CutsOutLocus.IsNoetherNormalization.exists_galois_closure`; its two density conditions
are checked near each maximal ideal of a test ring.
-/

section NormalizationPullback

open _root_.MvPolynomial _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory

/-- Pull-back along a Noether normalisation is injective on cohomology. Let `Y` be embedded in
projective space by `L`, `ξ` a point of `Y` over a field with coordinates `g`, and `Λ` a Noether
normalisation of `g`. Let `O ⊆ Γ ⊆ Y × ℙ^d` contain `(x, [Λ(v)])` for every coordinate vector `v` of
`x` solving the homogeneous equations of `g` (`hO`). Then pull-back along `O → ℙ^d` is injective on
`H^n` on `p`-adic tests with coefficients `genericCoeff` (a test with ring R ↦ R[1/p]), taking the
free abelian groups on points with values in `genericOver` (R ↦ R[1/p] as a `k`-algebra). -/
lemma New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective {p : ℕ} {k ι F : Type}
    [Field k] [EmbeddedInQpBar p k] [Field F] {R : CommRingCat} [Algebra R.carrier k] [Finite ι]
    [Algebra k F] {g : ι → CommAlgCat.of k F} {d n : ℕ} {Y : Over (AlgebraicGeometry.Spec R)}
    {Λ : Fin (d + 1) → ↥(homogeneousSubmodule ι k 1)} {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (CommAlgCat.of k F)}
    (hξ : IsCoordsWithUnit L ξ g) (hΛ : IsNoetherNormalization (k := k) Λ g)
    {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k d)} {O : Subfunctor Γ.toFunctor}
    (hO :
      ∀ {A : CommAlg k} {x : PointsIn Y A} {v : ι → A} {hv : span (Set.range (evalForms Λ v)) = ⊤},
        IsHomogeneousSolution k g v → IsCoordsWithUnit L x v →
          ∃ hΓ : (x, projSpace.mk (evalForms Λ v) hv) ∈ Γ.obj A,
        ⟨(x, projSpace.mk (evalForms Λ v) hv), hΓ⟩ ∈ O A) :
    Function.Injective
      (H.map genericCoeff (genericOver.whiskerLeft
        (freeAb.map (O.ι ≫ Γ.ι ≫ snd (algPointsOf k R Y) (projSpace k d)))) n) := by
  -- Points of `W`, the Galois cover of the cone of `g`, map to `O` once for each `σ ∈ G`, over
  -- one point of `ℙ^d`; `f`, `b` and `h_conj` come from the Galois hull.
  obtain ⟨G, B, _, f, b, hb, h_fin, h_inj, h_conj⟩ := hΛ.exists_galois_closure
  obtain ⟨hb_hom, hb_forms⟩ := forall_and.mp hb
  let T : PadicTest ⥤ CommAlg k := genericOver (p := p)
  let W : PadicTest ⥤ Type 1 := T ⋙ galoisCover L f b
  -- `convert`: the point of projective space carries a proof of unimodularity, which `rw` cannot
  -- rewrite; `Λ` takes `x.val.snd ∘ b σ` to `x.val.snd ∘ f ∘ X`.
  have h_mem (σ : G) (c : PadicTest) (x : W.obj c) :
      ∃ hΓ, ⟨(x.val.fst σ, projSpace.mk _ x.property.right), hΓ⟩ ∈ O (T.obj c) := by
    convert hO ((hb_hom σ).map x.val.snd) (x.property.left σ)
    -- three like goals: the vector, its unimodularity and the point are those of `x`
    all_goals simp [hb_forms, x.property.right]
  let t (σ : G) : W ⟶ T ⋙ O.toFunctor := .mk fun c ↦ ↾fun x ↦ ⟨_, (h_mem σ c x).snd⟩
  let π : T ⋙ O.toFunctor ⟶ T ⋙ projSpace k d :=
    T.whiskerLeft (O.ι ≫ Γ.ι ≫ snd (algPointsOf k R Y) (projSpace k d))
  have h_over (σ : G) : t σ ≫ π = t 1 ≫ π := rfl
  -- The transfer gives `ν ≫ ℤ[π] = card G • l`; by `h_eqv`, `l` is an equivalence once the image
  -- of `W` is dense in `ℙ^d` and the pairs with permuted tuples `(t σ)_σ` are dense in `W ×_ℙ W`.
  obtain ⟨Q, -, l, ν, -, -, h_transfer, h_eqv⟩ := exists_transfer_map h_over
  have h_test (c : PadicTest) : IsTest (T.obj c) := c.isTest.localization
  -- by Zariski descent, density may be checked near each maximal ideal of a test ring
  have h_zar :
      HasZariskiDescent (𝟭 PadicTest ⋙ genericOver ⋙ forget₂ (CommAlg k) CommRingCat)
        genericCoeff := by
    obtain ⟨e, -⟩ := exists_periodAlg_iso_genericAlg (p := p)
    exact hasZariskiDescent_genericOver (k := k) (𝟭 _) (hasPartitions_periodAlg _ e)
  suffices h_l : IsCohomEquiv genericCoeff l by
    exact injective_H_map_of_comp_eq_nsmul k Fintype.card_ne_zero h_transfer h_l n
  refine h_eqv _ (h_zar fun c x (m : Ideal (T.obj c)) hm ↦ ?_)
    (h_zar fun c x (m : Ideal (T.obj c)) hm ↦ ?_)
  · -- near `m`, a point `[w]` of projective space comes from `W`
    obtain ⟨⟨w⟩, hw : span (.range w) = ⊤⟩ := x
    obtain ⟨a, ha, h_cover⟩ :=
      exists_cover_point_near_prime hξ hb_hom hb_forms h_fin h_inj (h_test c) m hw
    refine ⟨a, ha, fun c' φ h_unit ↦ ?_⟩
    obtain ⟨y, v', hy, hv'⟩ :
        ∃ (y : G → PointsIn Y (T.obj c')) (v' : B →ₐ[k] T.obj c'),
          (∀ σ : G, IsCoordsWithUnit L (y σ) (v' ∘ b σ)) ∧ v' ∘ f ∘ X = T.map φ ∘ w :=
      h_cover _ (T.map φ) h_unit
    have h_span_w : span (Set.range (T.map φ ∘ w)) = ⊤ := unimodular.map (T.map φ) (a := ⟨w⟩) hw
    have h_span : span (Set.range (v' ∘ f ∘ X)) = ⊤ := by rwa [hv']
    have h_pt : projSpace.mk (v' ∘ f ∘ X) h_span = projSpace.mk (T.map φ ∘ w) h_span_w := by
      simp only [hv']
    exact ⟨⟨(y, v'), hy, h_span⟩, h_pt⟩
  · -- near `m`, two points of `W` over one point of projective space differ by some `τ : G`
    let x₀ : W.obj c := x.val 0
    let x₁ : W.obj c := x.val 1
    obtain ⟨u, hu⟩ : ∃ u : (T.obj c)ˣ, u • x₀.val.snd ∘ f ∘ X = x₁.val.snd ∘ f ∘ X :=
      projSpace.mk_eq_mk_iff_exists_unit.mp (x.property 0 1)
    obtain ⟨a, ha, τ, h_shift⟩ :=
      exists_map_mul_eq_map_near_prime h_conj (h_test c) m x₀.property.left x₁.property.left hu
    refine ⟨a, ha, fun c' φ h_unit ↦ ⟨.mulLeft τ, fun ρ ↦ ?_⟩⟩
    -- the two points lie over one point of projective space
    have h_base : (t 1 ≫ π).app c' (((cech (t 1 ≫ π) 1).map φ x).val 1) =
        (t 1 ≫ π).app c' (((cech (t 1 ≫ π) 1).map φ x).val 0) :=
      ((cech (t 1 ≫ π) 1).map φ x).property 1 0
    have h_eq : (x₀.val.fst (τ * ρ)).map (T.map φ) = (x₁.val.fst ρ).map (T.map φ) :=
      h_shift _ (T.map φ) h_unit ρ
    -- a point of `O` is determined by its point of `Y` and its point of projective space
    exact Subtype.ext (Subtype.ext (Prod.ext h_eq.symm h_base))

end NormalizationPullback

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.Map
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleCarrierBaseAlgCarrierObjHodgeTestAddCommGrpCatHodgeCoeff _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Variety.HodgeTatePair end GRHReadable.New.Variety.HodgeTatePair
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge–Tate maps λ_h on pairs (S, M): construction, properties and restriction

The field `k` is embedded in `ℚ̄_p`, so it has characteristic zero. For a `p`-adic test `S`, put
`T = S[1/p]`, and let `B_S = W(S^♭)[1/p] / (ker θ)²` be the square-zero extension
`New.Variety.thickeningOver` of `T` by `T`.
Put `B_{S,M} = B_S ×_T (T ⊕ M)`. All groups are `Ext` groups of functors to abelian groups
(`New.Variety.H`). On pairs `(S, M)` with `M = T ^ n`, the Hodge–Tate map `λ_h` restricts a Hodge
class to the pairs. It then composes it with the `h`-th Yoneda power of the class of a contraction
cocycle, followed by the projection to degree zero. So `λ_h` lands in the cohomology of `N(B_{S,M})`
on pairs. This map is natural, turns scaling by `t` into multiplication by `t ^ h`, and satisfies a
binomial product rule.

## Main definitions and results

* `New.Variety.HodgeTatePair`: pairs `(S, M)` with `M = T ^ n`; a map has a semilinear part
  `M → T' × M'`.
* `New.Variety.HodgeTatePair.contractionPow`: the `h`-th Yoneda power of the class of the
  contraction cocycle `New.Variety.HodgeTatePair.contractionCocycle`, followed by the projection to
  degree zero. It is `k`-linear (`New.Variety.HodgeTatePair.act_comp_contractionPow`)
  and has weight `h` (`New.Variety.HodgeTatePair.scaleModule_comp_contractionPow`).
* `New.Variety.hodgeTateMap`: restrict a class of `New.Variety.HodgeH` to these pairs and compose
  with `contractionPow h`. `New.Variety.restrictToPairs` maps the degree-`n` cohomology of `N(T)` on
  `p`-adic tests to the same target `New.Variety.PairH`.
* `New.Variety.PairRestrictBijective`: restriction along `B_{S,M} → T` is bijective on cohomology in
  all degrees.
* `New.Variety.PairRestrictBijective.exists_hodgeTateMap_eq`: under this hypothesis,
  `hodgeTateMap h x` for `x` of degree `q` comes from a class of degree `q + h`.
* `New.Variety.IsChartCovered.pairRestrictBijective`: `PairRestrictBijective` holds for `ℤ[X]` if
  `X` is covered by étale charts. The map `B_{S,M} → T` is a square-zero extension
  (`New.Variety.HodgeTatePair.isSquareZero_toGeneric`), so the lifts of a point of a chart of
  dimension `n` are represented by one pair `(S, T ^ n)`.

Notions from other files:
* `New.Variety.PadicTest`: a p-adic test, a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product.
* `New.Variety.Cocycle`: a 1-cocycle from F to G, homomorphisms D(f): F(c) → G(d) for f: c → d, with
  D(gf) = G(g)D(f) + D(g)F(f); `D.cohomClass` is its class in Ext¹(F, G).
* `New.Variety.contraction`: for semilinear φ = (φ₀, φ₁): M → T' × M', the map ⋀M → ⋀M' that
  contracts with φ₀ and applies φ₁.
* `New.Variety.TotalH`: the total Ext group, the direct sum of the Ext^n(N,F) over all n ≥ 0;
  `comp x y` is the Yoneda product, `x` followed by `y`.
* `New.Variety.HodgeH`: Hodge cohomology of a functor N on k-algebras, Ext^q from (A, M) ↦ N(A ⊕ M)
  to (A, M) ↦ ⋀_A M on pairs of a k-algebra A and a free module M = A^ι.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## The site of Hodge–Tate pairs and powers of the contraction class

* `New.Variety.HodgeTatePair.pairAlg`: the ring `B_{S,M} = B_S ×_T (T ⊕ M)`, with its projections
  `New.Variety.HodgeTatePair.toSqZero` to `T ⊕ M` and `New.Variety.HodgeTatePair.toGeneric` to `T`.
* `New.Variety.HodgeTatePair.contractionCocycle`: contraction with the component `M → T'` is a
  1-cocycle from `Λ = ⋀_T M` to `Λ`.
-/

/-! ## The Hodge–Tate maps λ_h: naturality, scaling and the product rule -/

section HodgeTateMap

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.HodgeTatePair _root_.GRHReadable.Finset _root_.Finset _root_.ExteriorAlgebra

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {N N' : AbFunctor (CommAlg k)}

set_option backward.isDefEq.respectTransparency false

/-- The binomial rule for the powers of the contraction class. Pairs are `(S, M)` with `S` a
`p`-adic test and `M = T^n`, `T = S[1/p]`; let `M`, `L` be functors on pairs, `M` with flat values.
Write `u_l(z)` for a class `z` with coefficients `formCoeff` (`(S, M) ↦ ⋀_T M`) followed by
`contractionPow l`. This is the `l`-th Yoneda power of the contraction class in `Ext¹`, then the
projection of `⋀ M` onto `T`. Write `x ∧ y` for `TotalH.cup` followed by `wedgePairing`, and `X × Y`
for `cross Y X`, the external product followed by `T ⊗ T → T`. For `x` of degree `a` and any `y`,
`u_l(x ∧ y) = ∑_{h ≤ l} C(l, h) (-1)^((a + h)(l - h)) u_h(x) × u_{l-h}(y)`. -/
lemma HodgeTatePair.contractionPow_cup {a : ℕ} {M L : AbFunctor HodgeTatePair} [HasFlatValues M]
    (l : ℕ) (x : H M formCoeff a) (y : TotalH L formCoeff) :
    comp (TotalH.cup x.toTotalH y) (pullbackAlong wedgePairing (contractionPow l)) =
      ∑ h ∈ range (l + 1), l.choose h • (-1 : k) ^ ((a + h) * (l - h)) •
        cross (comp y (contractionPow (l - h))) (comp x.toTotalH (contractionPow h)) := by
  -- Induction on `l`, by Pascal's rule: the contraction is a derivation of `formCoeff`, so its
  -- class passes the product by acting on the first factor or, with a sign, on the second.
  induction l generalizing a y with
  | zero =>
    -- Both sides are the product followed by the class of a map `⋀ M ⊗ ⋀ M → T`; the two maps
    -- agree because the degree-zero component `algebraMapInv` is multiplicative.
    simp [cross, cup_comp_homClass_right, ← homClass_comp, contractionPow, comp_assoc,
      cup_comp_homClass_left]
    refine congrArg (comp (x.toTotalH.cup y)) (congrArg TotalH.homClass ?_)
    exact abTensor_hom_ext fun X _ _ ↦ congrArg _ ((algebraMapInv (R := X.GenericRing)).map_mul ..)
  | succ l ih =>
    -- By the Leibniz rule the class of `contractionCocycle` after the wedge product splits into the
    -- two components of `tensorContractionCocycle`, which act on `x` and, with a sign, on `y`.
    rw [sum_choose_succ_nsmul fun _ _ ↦ _, contractionPow,
      ← TotalH.comp_assoc_of_sq tensorContractionCocycle_comp_wedgePairing]
    -- Expand the sum, insert the two components, and apply `ih` to both terms.
    simp [TotalH.homClass, Ext.mk₀_add, homClass_comp, ← comp_assoc,
      cup_comp_tensorContractionCocycle_π_true, cup_comp_tensorContractionCocycle_π_false,
      ← cup_comp_homClass_left, contractionPow]
    simp [comp_of, ih, smul_sum, comp_assoc]
    -- Compare term by term; what is left is an identity of signs.
    congr! 2 with h h_mem
    · -- terms where the contraction acts on `y`: moving it past `x` gives `(-1) ^ a`, and the
      -- grade involution on `contractionPow h` gives `(-1) ^ h`
      have h_sign : (-1 : k) ^ ((a + h) * (l - h + 1)) =
          (-1) ^ a * (-1) ^ h * (-1) ^ ((a + h) * (l - h)) := by ring
      simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp h_mem), h_sign, ← comp_of,
        scaleModule_comp_contractionPow, comp_smul, Nat.succ_sub, comp_assoc, contractionPow]
      module
    · -- terms where the contraction acts on `x`: the degrees `a + 1 + h` and `a + (h + 1)` agree
      simp [← comp_of, comp_assoc]
      module

/-- Product formula: let `N`, `N'` be functors from `k`-algebras to abelian groups, `x` a Hodge
class of degree `a` on `N` (with flat values) and `y` one of degree `b` on `N'`. Their product
`x ∧ y = cup exteriorAlg.mulPairing x y e`, through the wedge product, is a Hodge class of degree
`n = b + a` on `N ⊗ N'` (`abTensor`, objectwise), and `λ_l(x ∧ y) = ∑_{h ≤ l} C(l, h)
(-1)^((a + h)(l - h)) λ_h(x) × λ_{l-h}(y)`. On the right `New.Variety.HodgeTatePair.cross Y` is the
linear map `X ↦ X × Y`; the binomial coefficient and the sign multiply this map before it is applied
to `λ_h(x)`. -/
lemma hodgeTateMap_cup {n a b : ℕ} [HasFlatValues N] (x : HodgeH N a) (y : HodgeH N' b)
    (e : b + a = n) (l : ℕ) :
    hodgeTateMap l (N := abTensor N N') (cup exteriorAlg.mulPairing x y e) =
      ∑ h ∈ range (l + 1),
        (l.choose h • (-1 : k) ^ ((a + h) * (l - h)) • cross (hodgeTateMap (l - h) y))
          (hodgeTateMap h x) := by
  -- The restriction to `HodgeTatePair` respects products (`Comparison.pull_cup`), so this is
  -- `contractionPow_cup`.
  -- `erw`: the product is a Hodge class of `abTensor N N'` only after unfolding `HodgeH`
  erw [← contractionPow_cup, comp_assoc_of_eq (cup_of _ _ _ e)]
  have h_pull :
      (Comparison.restrict toHodgeTest hodgeCoeff).pull
          (Functor.whiskerRight toSqZero (abTensor N N')) n (cup exteriorAlg.mulPairing x y e) =
        cup wedgePairing
          ((Comparison.restrict toHodgeTest hodgeCoeff).pull (Functor.whiskerRight toSqZero N) a x)
          ((Comparison.restrict toHodgeTest hodgeCoeff).pull (Functor.whiskerRight toSqZero N') b y)
          e :=
    Comparison.pull_cup (by simp) x y e
  exact congrArg (fun z ↦ comp (Ext.toTotalH z) (contractionPow l)) h_pull

end HodgeTateMap

/-!
## Bijectivity of restriction along B_{S,M} → S[1/p] for chart-covered functors

`New.Variety.Comparison.pull` is the pull-back of classes between two sites, and
`New.Variety.genericCoeff` is the functor `S ↦ T`.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveNonvanishing
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.PerfectLine end GRHReadable.New.Variety.PerfectLine
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.thickeningOver end GRHReadable.New.Variety.thickeningOver
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge–Tate map does not kill point classes of the projective line and space

Let `k` be a field with an embedding in `ℚ̄_p`, and let `λ_h = New.Variety.hodgeTateMap h` be the
Hodge–Tate map of weight `h`, from Hodge cohomology to `p`-adic cohomology. We compute `λ₁` of the
symbol `[dT / T]` of the pair `(𝔸¹, 𝔸¹ ∖ 0)` through the extension `0 → T → Bˣ → Tˣ → 0`.

## Main definitions and results

* `New.Variety.thickeningOver.oneSubMu`, `New.Variety.thickeningOver.shortExact_oneSubMu`: the short
  exact sequence `0 → T → Bˣ → Tˣ → 0` whose first map is `t ↦ 1 - μ t`.
* `New.Variety.hodgeTateMap_symbolClass`: the image of `[dT / T]` comes from the product of the
  boundary class of the pair with the class of this extension.
* `New.Variety.projSpace.exists_hodgeTateMap_pointClass_line`: `λ₁` of the class of `[1 : 0]` in
  `ℙ¹` comes from a degree-two class `η` on `p`-adic tests such that `x ↦ x × η` is injective on
  functors with flat values.
* `New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero`: the class of a point of `ℙ^d` has a
  nonzero image under the Hodge–Tate map of weight `d`.

Notions from other files:
* `New.Variety.PadicTest`: a `p`-adic test, a non-empty family of cells (`New.Variety.IsCell`) with
  a ring map from `O_C` to their product; `R` denotes its ring.
* `New.Variety.thickeningOver`: the functor sending a `p`-adic test with ring `R` to the `k`-algebra
  `B = W(R♭)[1/p] / (ker θ)²`. `New.Variety.genericOver` sends it to `T = R[1/p]`, and
  `New.Variety.thickeningOver.proj : B → T` is the projection; its kernel is `μ T`, `μ = [ε] - 1`.
* `New.Variety.hodgeTateMap`: `λ_h` sends a Hodge class to a class on Hodge–Tate pairs (a `p`-adic
  test with a finite free module `M` over `T`). It restricts along `B ×_T (T ⊕ M) → T ⊕ M`, applies
  the `h`-th power of the contraction class, and projects `⋀M` to degree zero.
  `New.Variety.restrictToPairs` maps cohomology on `p`-adic tests to the same target.
* `New.Variety.symbolClass`: the class `[dT / T]` in the Hodge cohomology of the pair
  `(𝔸^d, 𝔸^d ∖ 0)`.
* `New.Variety.pointClass`: the class of a `k`-point `z` in Hodge cohomology of degree `d`, the
  image of a chosen class with support `z` and multiplicity `1` at `z`. Projective space
  `New.Variety.projSpace k d` sends `A` to the unimodular vectors in `A ^ (d + 1)` modulo units.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

/-!
## The Hodge–Tate map of the symbol [dT/T]

For a `p`-adic test with ring `R`, `T = R[1/p]` is `New.Variety.genericOver`, with additive group
`New.Variety.genericCoeff`.
-/

/-!
## The point class of the projective line

`New.Variety.hodgeTateMap h` is the Hodge–Tate map `λ_h` on Hodge cohomology.
`New.Variety.pointClass d z` is the class of a `k`-point `z`, and `New.Variety.cup` is the external
product of classes.
-/

section LinePointClass

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.MvPolynomial _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PerfectLine _root_.GRHReadable.New.Variety.thickeningOver _root_.CommAlgCat _root_.WittVector _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Variety.freeAb _root_.NNRat

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

/-- Followed by the projection `B → T = R[1/p]`, the Teichmüller coordinate does not change when the
point is twisted by `charTwist`, which multiplies `u` by `ε` or by `ε⁻¹`. -/
lemma teichmullerCoordinate_comp_proj_charTwist (c : PadicTest) (i : Bool)
    (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c) :
    (teichmullerCoordinate ≫ whiskerRight proj (affineSpace k 1)) c
        ⟨charTwist epsPow (cond i coeHom (-coeHom)) ≫ t.down⟩ =
      (teichmullerCoordinate ≫ whiskerRight proj (affineSpace k 1)) c t := by
  -- The twist multiplies `[u]` by `[ε ^ (±1)]`, and `[ε] = 1 + mulMu c 1` maps to `1` under `proj`.
  let θ : Multiplicative ℚ →* genericOver.obj c :=
    (proj (k := k) c).hom.toRingHom.toMonoidHom.comp
      ((teichmullerLift c).comp ((algebraMap OFlat _).toMonoidHom.comp epsPow))
  let sign : Multiplicative ℚ := .ofAdd ((cond i coeHom (-coeHom) : ℚ≥0 →+ ℚ) 1)
  have h_eps : sign ∈ θ.ker := by
    cases i <;> simp [θ, sign, teichmullerLift_epsTilt, proj_mulMu]
  -- After unfolding, the goal reads `proj [ε ^ (±1)] * proj [u] = proj [u]`.
  -- The first two exclusions keep `algebraMap` on the monoid algebra and `cond` as they stand;
  -- `mul_eq_right₀` and `mul_eq_mul_right_iff` would cancel `b` in `a * b = b`.
  simp [teichmullerCoordinate, affineSpace, charTwist, _root_.funext_iff,
    -AddMonoidAlgebra.coe_algebraMap, -Bool.cond_eq_ite, -mul_eq_right₀, -mul_eq_mul_right_iff]
  change θ sign * proj c (teichmullerLift c (t.down.hom (.single 1 1))) =
    proj c (teichmullerLift c (t.down.hom (.single 1 1)))
  rw [θ.mem_ker.mp h_eps, one_mul]

/-- The Teichmüller coordinate `A = New.Variety.teichmullerCoordinate` with its three properties:
(a) its formula, (b) `[u] [u⁻¹] = 1` on the torus, (c) invariance under `charTwist` after the
projection to `R[1/p]`. -/
lemma exists_teichmuller_coordinate :
    ∃ A : tilt ⋙ reprBy (monoidAlg ℚ≥0) ⟶ thickeningOver ⋙ affineSpace k 1,
      -- (a)
      (∀ (c : PadicTest) (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c),
        A c t = ⟨fun (_ : Fin 1) ↦ teichmullerLift c (t.down.hom (AddMonoidAlgebra.single 1 1))⟩) ∧
      -- (b)
      (∀ (c : PadicTest) (t : monoidAlg ℚ ⟶ tilt c),
        (A c ⟨discToTorus coeHom ≫ t⟩).down 0 * (A c ⟨discToTorus (-coeHom) ≫ t⟩).down 0 = 1) ∧
      -- (c)
      ∀ (c : PadicTest) (i : Bool) (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c),
        (A ≫ whiskerRight proj (affineSpace k 1)) c
            ⟨charTwist epsPow (cond i coeHom (-coeHom)) ≫ t.down⟩ =
          (A ≫ whiskerRight proj (affineSpace k 1)) c t :=
  ⟨teichmullerCoordinate, fun _ _ ↦ rfl, teichmullerCoordinate_mul_inv,
    teichmullerCoordinate_comp_proj_charTwist⟩

end New.Variety

end LinePointClass

/-! ## Point classes of projective space -/

section ProjectivePointClass

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Finset _root_.Finset _root_.CategoryTheory.CartesianMonoidalCategory _root_.CommAlgCat _root_.Fin _root_.GRHReadable.Polynomial _root_.Polynomial

set_option backward.isDefEq.respectTransparency false

/-- Let `k` be a field of characteristic zero with an embedding in `ℚ̄_p`, and let `X` be a functor
on `k`-algebras with an atlas of dimension `d` (separated, with finitely many charts, each having
`d` étale coordinates, that together contain every field-valued point). For a `k`-point `z` of `X`,
the class `pointClass d z` of `z` in degree-`d` Hodge cohomology is killed by `hodgeTateMap l` for
every `l ≠ d`. -/
lemma New.Variety.hodgeTateMap_pointClass_eq_zero_of_ne {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] {d l : ℕ}
    {X : CommAlg k ⥤ Type 1} [hX : HasAtlas d X] (z : X.obj (of k k)) (hl : l ≠ d) :
    hodgeTateMap l (pointClass (X := X) d z) = 0 := by
  -- By the fixed point formula for the identity and the constant map `z`, one class `x` has
  -- `HodgeH.scale t x = t ^ d • pointClass d z` for all `t`. Compare `t = 1` and `t = 2` under
  -- `hodgeTateMap l`, which turns `HodgeH.scale t` into `t ^ l` (`hodgeTateMap_scale`).
  obtain ⟨δ, hδ⟩ := exists_diagonal_map_scaledGraph_eq_sum_pointClass hX
  have h_coincidence : IsCoincidenceSet (𝟙 X) (constMap z) {z} := by
    simp [IsCoincidenceSet, ConstIfCoincident, constMap, map_map_structureMap (k := k)]
  have h_jacobian (t : k) (w : X.obj (of k k)) :
      HasJacobianRatio (E := k) (𝟙 X) (constMap z) d t (Matrix.scalar (Fin d) t).det w := by
    refine fun A _ ↦ ⟨.scalar _ t, rfl, fun _ _ γ _ _ hγ ↦ ?_⟩
    rw [A.eq_comp_of_map_point_eq _ (h_coincidence.1 _ hγ.symm)]
    simp
    -- The tangent vector `γ` of the constant map is zero; it is seen as `0` only up to unfolding.
    repeat erw [sub_zero]
  let x : HodgeH (freeAb.obj X) d := HodgeH.map (freeAb.map (lift (𝟙 X) (constMap z))) δ.baseChange
  have h_scale_eq (t : k) : HodgeH.scale t x = t ^ d • pointClass d z :=
    calc
      _ = H.map _ (freeAb.map (scaledGraph t (𝟙 X) (constMap z))) d δ.baseChange :=
        -- `scale t` and pull-back along the graph compose to pull-back along the scaled graph.
        (H.map_comp ..).symm.trans
          (congrArg (fun f ↦ H.map _ f d δ.baseChange) freeAb.hom_ext)
      _ = ∑ w ∈ {z}, (Matrix.scalar (Fin d) t).det • pointClass d w :=
        hδ _ _ _ t _ h_coincidence fun w _ ↦ h_jacobian t w
      _ = t ^ d • pointClass d z := by simp
  have h_one : hodgeTateMap l x = hodgeTateMap l (pointClass d z) := by
    simpa [hodgeTateMap_scale] using congrArg (hodgeTateMap l) (h_scale_eq 1)
  have h_two : (2 : k) ^ l • hodgeTateMap l (pointClass d z) =
      (2 : k) ^ d • hodgeTateMap l (pointClass d z) := by
    simpa [hodgeTateMap_scale, h_one] using congrArg (hodgeTateMap l) (h_scale_eq 2)
  by_contra h_ne
  have h_pow_cast : ((2 ^ l : ℕ) : k) = (2 ^ d : ℕ) := by simpa [smul_left_inj h_ne] using h_two
  exact hl (Nat.pow_right_injective le_rfl (Nat.cast_injective h_pow_cast))

end ProjectivePointClass

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.GaussValuation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gauss valuation of a polynomial over the ring of integers of ℚ̄_ℓ

The function `New.ellVal` agrees with the valuation `v` only on integral elements of `ℚ̄_ℓ`, so
almost everything is stated over their ring `ℤ̄_ℓ`. The first sections collect the rules of `v`
there and show that monic polynomials split, that every nonnegative rational number is the valuation
of some element, and that the residue field is algebraically closed. For a rational number `ρ ≥ 0`,
called the radius, and `g = ∑ y_i Y ^ i` put `v_ρ(g) = min_i (v(y_i) + ρ i)`.

* `New.Selmer.gaussVal`, `New.Selmer.gaussVal_le_eval`: `v(g(y)) ≥ v_ρ(g)` if `v(y) ≥ ρ`.
* `New.Selmer.exists_forall_ellVal_eval_eq_gaussVal`: for finitely many polynomials equality holds
  at one such point.
* `New.Selmer.gaussVal_mul`, `New.Selmer.gaussVal_eq_add_sum_roots`: `v_ρ` is additive on products,
  and it is given by `v₀(g)` and the valuations of the integral roots.
* `New.Selmer.exists_one_add_pow_eq`: a solution of `(1 + x') ^ j = 1 + x` of large valuation.
* `New.Selmer.le_ellVal_geom_sum`, `New.Selmer.ellVal_pow_sub_one_le`: bounds for the valuations of
  geometric sums of elements near `1` and of `ζ ^ j - 1` for roots of unity `ζ` of `ℓ`-power order.

Notions from other files:
* `New.ellVal`: the valuation `v` on `ℚ̄_ℓ` with `v ℓ = 1`, cut off below at `0`; `New.intQpBar ℓ`
  is the ring `ℤ̄_ℓ` of integral elements, and `x.1` is `x` as an element of `ℚ̄_ℓ`.
* `New.ThePrime ℓ`: `ℓ` is prime.

## Relation to the literature

Known result: Gauss norms and Gauss's lemma for polynomials over the integral elements of ℚ̄_ℓ.
Source: Bosch, Güntzer, Remmert, Non-Archimedean Analysis.
-/

noncomputable section

namespace New.Selmer

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing

open scoped _root_.GRHReadable.NNReal _root_.NNReal _root_.ENNReal _root_.NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {ι : Type*} {ρ ρ' : ℚ≥0}

/-! ### The valuation on integral elements -/

lemma norm_coe_le_one (x : intQpBar ℓ) : ‖x.1‖ ≤ 1 := x.2

/-! ### Roots of monic polynomials -/

/-! ### The Gauss valuation -/

/-! ### The Gauss valuation and the roots -/

/-! ### Powers of elements near `1`, geometric sums and roots of unity -/

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.ComparisonMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.Envelope end GRHReadable.New.Variety.Envelope
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.TimesBNat end GRHReadable.New.Variety.TimesBNat
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline comparison: bijectivity on étale charts and spanning of period cohomology

Write A_inf = `New.Period.Ainf`, A_max = `New.Period.Amax`, B_max = `New.Period.Bmax`, and 𝔡(B) =
`New.Variety.pdIdeal` B for the ideal of the x with n! ∣ x^n for all n. Here ξ = `New.Period.xi`
generates the kernel of θ : A_inf → O_C. Fix an action of A_inf on A_max satisfying
`New.Variety.CrysPeriodAlgebra`. For a functor P on O_C-algebras, the crystalline comparison
compares two cohomologies. The first is that of D ↦ P(D/𝔡(D)) on p-torsion-free p-complete
A_max-algebras D, with coefficients B_max ⊗ D. The second is that of P on p-adic tests. Finally, let
S be a complete discrete valuation ring with uniformiser p, let O_C be an algebra over a ring R with
a map R → S/𝔡(S), let A_max be an S-algebra, and assume a given natural map from D ↦ D/𝔡(D) (as
R-algebras via O_C → A_max/𝔡(A_max)) to D ↦ D/𝔡(D) (via R → S/𝔡(S)) on p-torsion-free p-complete
A_max-algebras is an isomorphism; let V be a subfunctor of a functor X on R-algebras with
`New.Variety.IsCharting` V (V covers X and is built from charts étale over tori). Then the classes
pulled back from D ↦ V(D/𝔡) on p-torsion-free p-complete S-algebras span the period cohomology of V
over B_max when it is finite.

## Main definitions and results

* `New.Variety.CrysPeriodAlgebra`: the properties of an A_inf-algebra structure on A_max that the
  comparison needs.
* `New.Variety.exists_crysPeriodAlgebra`: for each y in O_C with p ∣ y^N, there is an algebra
  structure as in `New.Variety.CrysPeriodAlgebra` that is equivariant for Frobenius and Galois and
  whose map O_C → A_max/𝔡(A_max) kills y.
* `New.Variety.HasCrysComparison`: the comparison along `New.Variety.crysThickening` and
  `New.Variety.testToPdReduction` is bijective in every degree.
* `New.Variety.hasCrysComparison_of_witt`, `New.Variety.hasCrysComparison_of_etale`:
  `New.Variety.HasCrysComparison` holds for P = Hom_{A_inf}(T, −), with scalars restricted from O_C
  to A_inf, when the A_inf-algebra T maps to W(b), for a perfect π-torsion-free O^♭-algebra b, by a
  map bijective on p-adic completions. It also holds for P = Hom(B, −) with B étale over O_C[G],
  where G is a ℚ≥0-module.
* `New.Variety.hasCrysComparison_chart`: the comparison holds for Hom_R(B, −) on O_C-algebras when B
  is étale over R[X_1, …, X_d], each X_i going to a unit t_i. Adjoining all roots of the t_i reduces
  it to `New.Variety.hasCrysComparison_of_etale`.
* `New.Variety.span_range_crysComparison_pull_eq_top`: for S a complete discrete valuation ring with
  uniformiser p, the classes pulled back from the cohomology of D ↦ V(D/𝔡) span the period
  cohomology of V over B_max when it is finite.

Notions from other files:
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p;
  π = p♭ = `New.Variety.pFlat` is ξ mod p, the zeroth Witt coefficient of ξ.
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product S (`ProdRing`); S^♭ is the tilt of S and θ : W(S^♭) → S is
  Fontaine's map.
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Variety.compatibleRoots`: The functor of characters ℚ≥0 → A on O_C-algebras A, with the twist
  by s ↦ (ε^s)^♯ as an endomorphism (a functor on O_C-algebras × Bℕ, `New.Variety.TimesBNat`).
* `New.Variety.IsLine`: A map Y → U from a functor with an endomorphism is a line if the cohomology
  of U maps bijectively to that of Y on the product with Bℕ.

## Relation to the literature

Known result: Crystalline comparison for p-adic étale cohomology with good reduction. Only
crystallinity is proved here. It is for cohomology on p-adic test rings, which is not identified
with étale cohomology. There is no filtration and no identification with crystalline cohomology.
Invariants come from p-complete torsion-free rings modulo elements with divided powers, and they are
compared on toric towers one coordinate at a time. Source: Bhatt, Morrow, Scholze, Integral p-adic
Hodge theory, 2018, Publ. IHÉS 128, Thm 1.1(i) (first proved in Faltings, Crystalline cohomology and
p-adic Galois representations, 1989); for the site, Bhatt, Prismatic F-gauges, 2022, Rem. 2.5.12;
for the line lemma, Andreatta–Brinon, Acyclicité géométrique de B_cris relatif, 2013, Comment. Math.
Helv. 88.
-/

noncomputable section

namespace New.Variety

/-!
## Frobenius-twisted actions of A_inf on A_max and their existence

The crystalline comparison uses A_max = `New.Period.Amax` as an algebra over A_inf =
`New.Period.Ainf` through a structure as in `New.Variety.CrysPeriodAlgebra`;
`New.Variety.exists_crysPeriodAlgebra` builds one from the usual map composed with a power of
Frobenius.

* `New.Variety.integersToPdQuotient`: the ring map O_C → A_max/𝔡(A_max) induced by such an algebra
  structure.
-/

/-!
## The comparison map and its bijectivity for étale algebras over O_C[G]

* `New.Variety.crysThickening`: a test S goes to D_S, the p-adic completion of A_max ⊗ W(S^♭).
* `New.Variety.testToPdReduction`: the O_C-algebra map S → D_S/𝔡(D_S) with θ(x) ↦ 1 ⊗ x.
-/

section CrystallineEtale

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period _root_.CategoryTheory.ObjectProperty _root_.CommAlgCat _root_.ULift _root_.CategoryTheory.ULift _root_.RingHom _root_.GRHReadable.New.Variety.PadicTest
open _root_.WittVector hiding map_surjective

variable {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]

open scoped _root_.GRHReadable.TensorProduct _root_.TensorProduct in
/-- Let b be a perfect π-torsion-free O^♭-algebra (π = ξ mod p, `New.Variety.pFlat`), and let
k : T → W(b) be an A_inf-algebra map that induces a bijection of p-adic completions. Then the
crystalline comparison `New.Variety.HasCrysComparison` is bijective for S ↦ Hom_{A_inf}(T, S) on
O_C-algebras, with scalars restricted to A_inf. -/
lemma hasCrysComparison_of_witt (b : FullSubcategory IsPerfectTorsionFree)
    {T : CommAlg (WittVector p OFlat)} (k : T ⟶ wittFunctor.obj b.obj)
    (hk : IsCompletionBijective p k.hom.toLinearMap) :
    HasCrysComparison (restrictAlg Ainf OC ⋙ reprBy T) := by
  -- Both `Hom(T, E / 𝔡)` on `CrysTest Amax` and `Hom(T, S)` on tests are represented through `b`:
  -- the first by `A = periodAlg b`, the second is `Hom(b, S^♭)`. So the claim is the comparison for
  -- these functors (`Comparison.isBijective_congr`), where both cohomologies are read off at `b`.
  obtain ⟨h_perf, h_reg⟩ : PerfectRing b.obj p ∧ IsSMulRegular b.obj pFlat := b.property
  let A : CrysTest Amax := ⟨(periodAlg Amax).obj b.obj,
    isCompleteTorsionFree_completion (isSMulRegular_tensor_witt h.regular ⟨h_perf, h_reg⟩)⟩
  let toAm : tilt ⋙ reprBy b.obj ⟶ crysThickening ⋙ reprBy A :=
    tilt.whiskerLeft (pointMap (Y := periodAlg .. ⋙ reprBy _) ⟨𝟙 _⟩) ≫
      .mk fun _ ↦ by exact ↾fun f ↦ ⟨⟨f.down⟩⟩
  refine Iff.mpr (Comparison.isBijective_congr (v := toAm)
    (p := pointMap ⟨k ≫ algBaseChangeAdj.homEquiv _ _ ((algCompletion.of ..).app _) ≫
      toPdReduction.app A⟩)
    (p' := homTiltIso.hom ≫ algFunctor.whiskerLeft (pointMap ⟨k ≫ algBaseChangeAdj.unit.app _⟩)) ?_
    (.of_bijective fun E ↦ ?_) (.of_bijective fun c ↦ ?_)) ?_
  · -- The square commutes: both ways send `x` in `W b` to the class of `1 ⊗ₜ x`
    -- (`testToPdReduction_theta`).
    ext
    refine up_inj.mpr (ext_apply fun _ ↦ (congrArg _ (thetaIso_hom_one_tmul ..)).trans ?_)
    exact (testToPdReduction_theta ..).trans (congrArg _ (.symm (adicMap_algebraMap ..)))
  · -- `Hom(A, E) = Hom(Amax ⊗ W b, E) = Hom(W b, E) = Hom(W b, E / 𝔡) = Hom(T, E / 𝔡)`; the ring
    -- `E / 𝔡` is complete because `p = 0` there.
    let X : CommAlg Amax := (algBaseChange Amax).obj (wittFunctor.obj b.obj)
    have bij_cpl : Bijective fun g : (algCompletion Amax p).obj X ⟶ E.obj ↦
        (algCompletion.of Amax p).app X ≫ g :=
      (isCompletionBijective_completion (S := Amax) (B := X)).comp_bijective
        ((algCompletion.of Amax p).app X) E.property.complete
    refine map_bijective.mpr ((hk.comp_bijective _ ?_).comp
      ((bijective_comp_toPdReduction_app E b.obj).comp
      ((algBaseChangeAdj.homEquiv _ _).bijective.comp
        (bij_cpl.comp InducedCategory.homEquiv.bijective))))
    -- `p = 0` in `E / 𝔡`, so the `p`-adic topology there is discrete.
    show IsAdicComplete (span {(p : E.obj ⧸ pdIdeal E.obj)}) (E.obj ⧸ pdIdeal E.obj)
    rw [E.p_eq_zero_mod_pdIdeal, span_singleton_zero]
    infer_instance
  · -- `Hom(b, S^♭) = Hom(OC ⊗ W b, S) = Hom(W b, S) = Hom(T, S)`.
    exact ((map_bijective.mpr (hk.comp_bijective _ c.isAdicComplete_prodRing)).comp
      (pointMap_algBaseChange_unit_bijective ..)).comp
      (homTiltIso.app _).toEquiv.bijective
  · -- Almost descent (`isAcyclicOnPerfect_almostCoeff`) gives the comparison for the coefficients
    -- `b ⊗ (OFlat ⊗ Amax) ⊗ 𝔪`; `CoeffCompBijective.periodAlg_of_almostCoeff` lifts it to the
    -- coefficients `Bmax ⊗ periodAlg b`. In both uses of `transfer` the maps of coefficients are
    -- identities and the points correspond by definition.
    let tiltTorsionFree : PadicTest ⥤ FullSubcategory IsPerfectTorsionFree :=
      lift _ tilt isPerfectTorsionFree_tilt
    let u : tilt ⋙ reprBy b.obj ⟶ tiltTorsionFree ⋙ reprBy b := .mk fun _ ↦ ↾fun f ↦ ⟨⟨f.down⟩⟩
    have h_almost : CoeffCompBijective (𝟙 (tiltTorsionFree ⋙ ι _)) (freeAbMap u)
        (almostCoeff (OFlat ⊗[Ainf] Amax)) := by
      refine (isAcyclicOnPerfect_almostCoeff h.pFlat_smul_eq_zero b.obj).transfer bijective_id
        fun c f x ↦ ?_
      rw [Functor.whiskerRight_id']
      rfl
    have h_period : CoeffCompBijective (𝟙 (tiltTorsionFree ⋙ ι _)) (freeAbMap u)
        (asModules (periodAlg Amax) ⋙ tensorWith Bmax Bmax) :=
      h_almost.periodAlg_of_almostCoeff (hasFlatBaseChange_freeAb_reprBy _) h.toIsPeriodRingPair
        (fun _ _ ↦ hasFlatBaseChange_of_iso_reprBy homTiltIso.symm ..) (fun b ↦ b.property)
        isPerfectTorsionFree_tilt
    refine .transfer h_period bijective_id fun c f x ↦ ?_
    rw [Functor.whiskerRight_id']
    rfl

open _root_.AddMonoidAlgebra _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.AlgebraMonoidAlgebra in
/-- Let G be a commutative (additive) monoid that is a module over ℚ≥0, and B an O_C-algebra étale
over the monoid algebra O_C[G] compatibly with O_C, with A_max carrying the standing structure
`CrysPeriodAlgebra`. Then for P = Hom(B, −), restriction along `crysThickening` and
`testToPdReduction` is bijective in every degree (`New.Variety.HasCrysComparison`). The map goes
from the cohomology of D ↦ Hom(B, D/𝔡(D)) on p-torsion-free p-complete A_max-algebras D, with
coefficients B_max ⊗ D and 𝔡 the ideal `New.Variety.pdIdeal`, to the cohomology of S ↦ Hom(B, S) on
p-adic tests. -/
lemma hasCrysComparison_of_etale (G : Type) [AddCommMonoid.{0} G] [Module ℚ≥0 G] (B : CommAlg OC)
    [Algebra OC[G] B] [IsScalarTower OC OC[G] B] [Etale OC[G] B] :
    HasCrysComparison (reprBy B) := by
  -- Lift `B` to an étale `T` over `W = Ainf[G]` and let `b` be its base change to `OFlat[G]`, a
  -- perfect ring. A map `T → W(b)` that is bijective on `p`-adic completions feeds
  -- `hasCrysComparison_of_witt`.
  let W : Type := Ainf[G]
  obtain ⟨T, h_etale, ⟨liftIso⟩⟩ :
      ∃ T : CommAlg W, Etale W T ∧ Nonempty (OC[G] ⊗[W] T ≃ₐ[OC[G]] B) :=
    exists_etale_lift W OC[G] B (map_surjective _ theta_surjective)
  algebraize [(algebraMap W T).comp (algebraMap Ainf W)]
  let bc S [CommRing S] [Algebra Ainf S] : S[G] ⊗[W] T ≃ₐ[S] S ⊗[Ainf] T :=
    IsPushout.cancelBaseChangeAlg Ainf S W S[G] T
  let b : CommAlg OFlat := CommAlgCat.of OFlat (OFlat[G] ⊗[W] T)
  have h_perf : PerfectRing b p :=
    perfectRing_of_etale _ b (k := perfectRing_monoidAlgebra G) natCast_eq_zero_of_algebra_oFlat
  -- `b` is flat over `OFlat`.
  have h_reg : IsSMulRegular b pFlat :=
    (Module.Flat.trans _ OFlat[G] _).isTorsionFree.isSMulRegular (.of_ne_zero pFlat_ne_zero)
  obtain ⟨k, hk⟩ : ∃ k : CommAlgCat.of Ainf T ⟶ wittFunctor.obj b,
      IsCompletionBijective p k.hom.toLinearMap :=
    exists_isCompletionBijective_witt_tensor G T h_perf
  -- `B ≅ OC ⊗ T`, so `Hom(B, -)` on `OC`-algebras is `Hom(T, -)` over `Ainf`.
  let iso : reprBy B ≅ restrictAlg Ainf OC ⋙ reprBy (.of Ainf T) :=
    reprFunctor.mapIso (isoMk ((bc _).symm.trans (liftIso.restrictScalars _))).op ≪≫
      isoOfAppBijective _ (pointMap_algBaseChange_unit_bijective (.of Ainf T))
  have h_witt : HasCrysComparison (restrictAlg Ainf OC ⋙ reprBy (.of Ainf T)) :=
    hasCrysComparison_of_witt ⟨b, h_perf, h_reg⟩ k hk
  -- `(… :)` elaborates the term before unifying it with the goal
  exact (((Comparison.isClosedClass (.restrict crysThickening crysPeriodCoeff)
    testToPdReduction).iff_of_isIso (freeAb.map iso.hom)).mpr h_witt :)

end CrystallineEtale

/-!
## Root systems of a unit form a line on p-torsion-free p-complete A_max-algebras

Here 𝔡(D) is the ideal `New.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and a unit is taken
in D/𝔡(D).
-/

/-!
## The comparison on a chart étale over a torus

A root system of t is a character of ℚ≥0 with value t at 1.
-/

section CrystallineChart

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddMonoidAlgebra _root_.CommRingCat _root_.RingHom _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.Algebra.TensorProduct _root_.MvPolynomial _root_.Fin _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.TimesBNat _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ULift _root_.CategoryTheory.ULift

variable {p : ℕ} [ThePrime p]

/-- Assume the conditions `CrysPeriodAlgebra` on A_max. On p-adic tests (`PadicTest.algFunctor`
sends a test to its O_C-algebra), the root systems of every unit form a line
(`CompatibleRootsAreLines`) for the coefficients of the crystalline comparison, B_max ⊗ D read on
the thickening `crysThickening` of the test. That is, for every test A and unit y of its
O_C-algebra, the projection from the root systems of y to Hom(A, −) is bijective on cohomology with
these coefficients. -/
lemma compatibleRootsAreLines_padicTest [h : CrysPeriodAlgebra] :
    CompatibleRootsAreLines (crysThickening ⋙ crysPeriodCoeff) PadicTest.algFunctor := by
  intro c v hv
  -- The fibre `Y` is a line for the coefficients `S^♭ ⊗ (O^♭ ⊗ A_max) ⊗ 𝔪` (`h_line`), and it has
  -- flat base change once the action of `ℕ` is forgotten (`h_fp`).
  obtain ⟨h_fp, h_line⟩ := c.isLine_compatibleRoots
    (isAcyclicOnPerfect_almostCoeff h.pFlat_smul_eq_zero) v
    hv
  let Y : PadicTest × SingleObj (Multiplicative ℕ) ⥤ Type 1 :=
    compatibleRootsAt PadicTest.algFunctor v
  -- Base change to `Period.Bmax` holds for `Y × ℕ` by `isLine_fst`, hence for `Y`.
  have h_flat (G : CommAlg Period.OFlat ⥤ ModuleCat Period.Amax) :
      AllBijective
        (baseChangeMap Period.Bmax Period.Bmax (freeAb Y)
          ((TimesBNat.fst PadicTest ⋙ PadicTest.tilt) ⋙ G) ·) := by
    have h_nat :=
      (isLine_fst.baseChangeMap_bijective_iff (T := Period.Bmax) (M := Period.Bmax)
          (Φ := PadicTest.tilt ⋙ G) (β := 𝟙 _) h_fp).mpr
        ((coeffCompBijective_id_iff_restrict (.refl _)).mpr isLine_fst)
    -- `(… :)` elaborates the term first; unifying it with the goal directly times out
    exact (HasBaseChange.devissage.isClosedClass.of_prod_nat h_nat :)
  -- Lift from these coefficients to `B_max ⊗ (A_max ⊗ W(S^♭))^`.
  -- `(… :)` elaborates the term first; unifying it with the goal directly times out
  exact ((coeffCompBijective_id_iff_restrict (.refl _)).mp
    (.periodAlg_of_almostCoeff (hasFlatBaseChange_freeAb_reprBy _) h.toIsPeriodRingPair h_flat
      PadicTest.isPerfectTorsionFree_tilt (fun X ↦ X.fst.isPerfectTorsionFree_tilt)
      ((coeffCompBijective_id_iff_restrict (.refl _)).mpr h_line)) :)

/-- Crystalline comparison on a chart. Assume `New.Variety.CrysPeriodAlgebra`, let O_C be an
R-algebra, and let t_1, …, t_d be units of the R-algebra B such that the map R[X_1, …, X_d] → B,
X_i ↦ t_i (`polyEval t`), is étale. Then the functor of R-algebra maps from B to O_C-algebras
satisfies `New.Variety.HasCrysComparison`: restriction from p-complete p-torsion-free A_max-algebras
to p-adic tests is bijective on cohomology. -/
lemma hasCrysComparison_chart [h : CrysPeriodAlgebra] {R : Type} [CommRing R] [Algebra R OC] {d : ℕ}
    {B : CommAlg R} (t : Fin d → B) (ht : Etale (polyEval t)) (hu : ∀ i : Fin d, IsUnit (t i)) :
    HasCrysComparison (restrictAlg R OC ⋙ reprBy B) := by
  -- Adjoin all roots of the `t i`: `B' = OC[G] ⊗ B` over `R[X]`, `G = ℚ≥0 ^ d`, is étale over the
  -- monoid algebra, and it represents points of `B` together with root systems of the `t i`.
  let G : Type := Fin d → ℚ≥0
  let g : MvPolynomial (Fin d) R →ₐ[R] OC[G] := aeval fun i ↦ of OC G (Pi.single i 1)
  algebraize [g.toRingHom, polyEval t]
  let B' : CommAlg OC := .of _ (OC[G] ⊗[MvPolynomial (Fin d) R] B)
  have tmul_eq (x : MvPolynomial (Fin d) R) : g x ⊗ₜ 1 = 1 ⊗ₜ polyEval t x := tmul_one_eq_one_tmul x
  -- Algebra maps from `OC[G]` are `d`-tuples of characters of `ℚ≥0`.
  let e (A : CommAlg OC) : (OC[G] →ₐ[OC] A) ≃ (Fin d → Multiplicative ℚ≥0 →* A) :=
    (lift OC A G).symm.trans (Pi.monoidHomMulEquiv (fun _ ↦ Multiplicative _) A).1
  -- The universal point is `b ↦ 1 ⊗ b`; the universal root systems are `e _ includeLeft`.
  let x : (restrictAlg R _ ⋙ reprBy B).obj B' :=
    ⟨CommAlg.homOfRingHom includeRight.1 fun c ↦ by simpa using! (tmul_eq (C c)).symm⟩
  refine .isBijectiveOn_of_compatibleRoots compatibleRootsAreLines_crysTest
    compatibleRootsAreLines_padicTest
    (hasCrysComparison_of_etale G B') (fun i ↦ {app _ := ↾fun y ↦ ⟨y.down.hom (t i)⟩}) x
    (e _ includeLeft) (fun i _ _ ↦ (hu i).map _)
    (fun i ↦ up_inj.2 (by simpa [g] using! tmul_eq (X i))) fun A ⟨y⟩ ↦ ?_
  -- A point `y` of `B` and a map `F` from `OC[G]` that agree on `R[X]` glue uniquely through `B'`.
  refine (e A).forall_congr_right.1 fun F hF ↦ ?_
  have pushout := isPushout_tensorProduct (MvPolynomial (Fin d) R) OC[G] B
  -- `F` and `y` agree on `R[X]`; after `simp` both goals are the commuting facts
  obtain ⟨f, hf_left, hf_right⟩ := pushout.exists_desc (ofHom F.1) (ofHom y.1.1) <| by
    ext c <;> simp [g, algebraMap_toAlgebra]
    · -- On constants both are maps of `R`-algebras.
      exact (F.commutes _).trans (y.hom.commutes _).symm
    · exact up_inj.1 (hF _)
  refine ⟨⟨CommAlg.homOfRingHom f.hom fun c ↦
    (ConcreteCategory.congr_hom hf_left _).trans (F.commutes c)⟩, ⟨?_, fun i ↦ ?_⟩, ?_⟩
  · exact congr(⟨CommAlg.homOfRingHom $hf_right.1 _⟩)
  · ext
    exact ConcreteCategory.congr_hom hf_left _
  · -- Uniqueness: `y` and `F` are the restrictions of `f'` to the two factors.
    rintro ⟨f'⟩ ⟨⟨⟩, hf'⟩
    cases (e A).injective (a₁ := f'.1.comp includeLeft) (funext hf')
    cases pushout.hom_ext hf_left hf_right
    rfl

end CrystallineChart

/-!
## Spanning of period cohomology by crystalline classes

Here S is a ring with a map r : R → S/𝔡(S), O_C is an R-algebra, A_max an S-algebra, and V a
subfunctor of a functor X on R-algebras.

* `New.Variety.crysComparison`, `New.Variety.toCrysPoints`: the comparison from p-torsion-free
  p-complete S-algebras to p-adic tests, and the map from V on p-adic tests to D ↦ V(D/𝔡).
-/

section CrystallineClasses

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Period _root_.Submodule _root_.LinearEquiv _root_.IsDiscreteValuationRing _root_.MvPolynomial _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.Module _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.Module.Flat _root_.LinearMap _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.Submodule.Quotient _root_.Module.Quotient _root_.GRHReadable.New.Variety.Envelope

variable {p : ℕ} [ThePrime p]
  {S R : Type} [CommRing S] [CommRing R]
  {r : R →+* S ⧸ pdIdeal S} {X : CommAlg R ⥤ Type 1} (V : Subfunctor X)

variable [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax]
  (i : pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙
    pdReduction r)

attribute [-instance] addCommGroupH in
/-- Let S be a p-torsion-free p-complete discrete valuation ring with uniformiser p, and 𝔡(D) the
ideal of x with n! ∣ xⁿ for all n. On p-torsion-free p-complete A_max-algebras D, let `i` be an
isomorphism of R-algebras from D/𝔡(D), reduced along O_C → A_max/𝔡(A_max), to D viewed over S and
reduced along `r`. Let `V` be a subfunctor of the functor `X` on R-algebras with `IsCharting V`.
Suppose that for every degree, the cohomology of V on p-adic tests c (products of cells with a map
from O_C) is a finite B_max-module, with coefficients B_max ⊗ D, where D is the completed
A_max ⊗ W(c^♭). Then in each degree n it is spanned over B_max by the classes pulled back along
`New.Variety.crysComparison` from H^n of D ↦ V(D/𝔡(D)). -/
lemma span_range_crysComparison_pull_eq_top (hi_iso : IsIso i) [IsDomain S]
    [IsDiscreteValuationRing S] (hS : IsCompleteTorsionFree S) (hV : IsCharting V)
    (hp : Irreducible (p : S))
    (h_fin : ∀ n : ℕ,
      Module.Finite Bmax
        (H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n))
    (n : ℕ) :
    Submodule.span Bmax
      (Set.range (crysComparison.pull (freeAbMap (toCrysPoints V i)) n)) = ⊤ := by
  -- Work on `p`-torsion-free complete `S`-algebras `D`, with `N` the free abelian group on the
  -- points of `V` in `D / 𝔡`. We identify the period cohomology with `Bmax ⊗ Amax ⊗ H^n(N, D)`, so
  -- that the elements `1 ⊗ 1 ⊗ z` go to crystalline classes. Flat base change applies because
  -- `Amax` is torsion-free over the discrete valuation ring `S`.
  have h_torsionFree : IsTorsionFree S Amax := by
    -- `p` is regular on `Amax`, and every nonzero element of `S` divides a power of `p`.
    refine isTorsionFree_of_dvd_pow h.isSMulRegular_natCast fun ht ↦ ?_
    obtain ⟨k, hk⟩ := associated_pow_irreducible ht hp
    exact ⟨k, hk.dvd⟩
  algebraize [r, (algebraMap Amax Bmax).comp (algebraMap S Amax)]
  let N : CrysTest S ⥤ Ab := freeAb.obj (pdReduction r ⋙ V.toFunctor)
  -- Completed base change `L` along `S → Amax` is left adjoint to restriction of scalars.
  let L : CrysTest S ⥤ CrysTest Amax := crysBaseChange
  let adj : L ⊣ CrysTest.restrictScalars S := crysBaseChangeAdj
  -- Flat base change and the crystalline comparison hold on charts, hence on `V`.
  have hN : HasFlatBaseChange N := hasFlatBaseChange_freeAb_pdReduction_of_isCharting V hV
  obtain ⟨-, h_charts⟩ := hV
  -- The comparison: `H^n(N, Bmax ⊗ L D)` is the period cohomology of `V` on `p`-adic tests.
  -- By `adj` one may pass from `S`-algebras to `Amax`-algebras, where it holds on charts.
  have h_cmp :
      CoeffCompBijective (counitCoeff adj crysThickening (ι _)) (freeAbMap (toCrysPoints V i))
        (tensorWith Bmax Bmax) := by
    have h_toCrysPoints : 𝟙 _ ≫ toCrysPoints V i =
        whiskerRight testToPdReduction _ ≫ crysThickening.whiskerLeft (whiskerRight i _) := by
      rw [Category.id_comp, toCrysPoints, whiskerRight_comp]
      rfl
    refine coeffCompBijective_counitCoeff adj crysThickening (ι _) (tensorWith Bmax Bmax) _
      (((Comparison.restrict ..).isBijective_congr h_toCrysPoints (.of_isIso _) (.of_isIso _)).2 ?_)
    exact h_charts _ ((isClosedClass (.restrict ..) testToPdReduction).comap (restrictAlong _))
      fun b ↦ hasCrysComparison_chart _ b.etale
  -- `θ n` goes from `Bmax ⊗ H'`, where `H'` has the completed coefficients `L D`, to the period
  -- cohomology: flat base change, then the comparison.
  let θ (n : ℕ) :
      Bmax ⊗[Amax] H N (moduleCoeff ((L ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) n ≃ₗ[Bmax]
        H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n :=
    ofBijective _ (hN Amax Bmax Bmax _ n) ≪≫ₗ ofBijective (pullₗ ..) (h_cmp n)
  -- `flatEquiv` is flat base change, and `complMap` passes from the coefficients `Amax ⊗ D` to
  -- their completion `L D`.
  let flatEquiv : Amax ⊗[S] H N (moduleCoeff (asModules (ι _))) n ≃ₗ[Amax]
      H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) n :=
    ofBijective _ (hN S Amax Amax (asModules (ι _)) n)
  let complMap : H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) n →ₗ[Amax]
      H N (moduleCoeff (asModules (L ⋙ ι _))) n :=
    pullₗ (φ := 𝟭 _) (whiskerRight toCrysBaseChange (asModules (𝟭 _))) (𝟙 N) n
  -- Completion of the coefficients is bijective on cohomology, as `Bmax ⊗ H^m(N, L D)` is finite.
  have hu : Bijective complMap :=
    bijective_pullₗ_toCrysBaseChange hS hp hN (fun m ↦ (h_fin m).equiv (θ m).symm) n
  let e :
      Bmax ⊗[Amax] (Amax ⊗[S] H N (moduleCoeff (asModules (ι _))) n) ≃ₗ[Bmax]
        H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n :=
    (flatEquiv ≪≫ₗ ofBijective complMap hu).baseChange Amax Bmax _ _ ≪≫ₗ θ n
  -- For `z` in `H^n(N, D)`, `e (1 ⊗ 1 ⊗ z)` is the crystalline class of `z`: both are images of `z`
  -- under maps of coefficients, which agree by the triangle identity of `adj`.
  have h_pull_push (z : H N (moduleCoeff (asModules (ι _))) n) :
      (ofModuleHom (crysThickening ⋙ CrysTest.restrictScalars S)
          (whiskerRight (counitCoeff adj crysThickening (ι _))
            (tensorWith Bmax Bmax))).pull (freeAbMap (toCrysPoints V i)) n
        (push N (tensorWith.mk Amax 1 (asModules (ι _)) ≫
            coeffMap (whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))) ≫
              tensorWith.mk Bmax 1 ((L ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) n z) =
        crysComparison.pull (freeAbMap (toCrysPoints V i)) n z := by
    refine (crysComparison.pull_push _ _ _ ?_ ..).trans (Ext.comp_mk₀_id _)
    ext c x
    exact congr(⟨_ ⊗ₜ $(adj.right_triangle_components (crysThickening.obj c)) _⟩)
  -- The elements `1 ⊗ 1 ⊗ z` span the source of `e`, so it is enough that `e` send each of them
  -- to a crystalline class.
  -- That is, the quotient by the span, precomposed with `e`, is zero on all `1 ⊗ 1 ⊗ z`.
  refine (orderIsoMapComap e).symm.injective ((ker_mkQ _).symm.trans (ker_eq_top.2 ?_))
  ext z
  refine (Quotient.mk_eq_zero _).2 (subset_span ⟨z, .symm ?_⟩)
  -- Unfolding `e` on `1 ⊗ 1 ⊗ z` gives the left side of `h_pull_push z`.
  simpa [e, complMap, flatEquiv, θ, ← push_comp, pullₗ, pull_id_eq_push] using h_pull_push z

end CrystallineClasses

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.ComparisonTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The primitive comparison theorem and finiteness of p-adic cohomology

This file concerns a proper scheme `Y` over `R` that is charted over an algebraic closure `Ω` of `ℚ`
(`New.Variety.IsCharted`). A p-adic test is a product of valuation rings over `O_C`, the integers of
`ℂ_p`, and `O^♭` is the tilt of `O_C`. The primitive comparison theorem compares the mod `p`
cohomology of `Y`, tensored with `O^♭`, with the cohomology of its points in p-adic tests with
tilted coefficients.

## Main definitions and results

* `New.Variety.finite_and_primitive_comparison`: let `Y` be proper over `R` and charted over `Ω`,
  and assume `IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))`. Then `Y_Ω` has flat base change and
  finite mod `p` cohomology, and the comparison map is bijective.
* `New.Variety.finite_padic_cohomology`: the cohomology with coefficients `ℤ_p` is finitely
  generated; hence `New.Variety.ellAdicCohom R Ω n`, which is `ℚ_p ⊗` this module, is
  finite-dimensional at `Y`.
* `New.Variety.ellAdicCohom.continuous_galoisAction`: the Galois action
  `New.Variety.ellAdicCohom.galoisAction` is continuous, tested on a vector and a linear map to
  `Q̄_p ^ N`. Modulo `p ^ k` a class is defined over finitely many elements of `Ω`, so it is fixed
  by an open subgroup.

Notions from other files:
* `New.Variety.genericTestOver`: The functor sending a p-adic test with ring R to R[1/p], a test
  over Ω with algebra structure through Ω → ℂ_p.
* `New.Variety.primitiveMap`: The natural map O^♭ ⊗ LC(Spec S[1/p], 𝔽_p) → S^♭ on p-adic tests S,
  with LC the locally constant functions; its source is `New.Variety.oFlatLocConst`.
* `New.Variety.HasFlatBaseChange` N: M ⊗ Hⁿ(N, Φ) → Hⁿ(N, M ⊗ Φ) is bijective for flat M.
* `New.Variety.testPoints`: For R → O_C, the functor sending an R-scheme X to the functor S ↦ X(S)
  of its points over R in p-adic tests.
* `New.Variety.H`: `H N F n` is Extⁿ(N, F) among functors to abelian groups; for
  `N = freeAb X = ℤ[X]` it is the cohomology Hⁿ(X, F). `testIncl ⋙ X` restricts `X` to test rings.

## Relation to the literature

Known result: Finiteness and Galois continuity of p-adic étale cohomology. The result is stated for
cohomology on test rings, not identified with étale cohomology, of proper schemes charted over an
algebraic closure of Q, with constant coefficients, where integral coefficients are the Witt vectors
of the mod p functions. Finiteness is lifted from finiteness modulo p, which comes from the
primitive comparison. Source: SGA 4, Exp. XIV (Artin), finiteness for proper morphisms; Scholze 2013
Thm 1.1; by duality, Zavyalov arXiv 2301.03821 Appl. 1.3.4.

See also `Lib.PadicComparison.HodgeTate.PeriodMap`.
-/

/-! ## The primitive comparison theorem and flat base change -/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Period _root_.TensorProduct.AlgebraTensorModule _root_.AlgebraicGeometry _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.Comparison _root_.DirectSum _root_.ULift _root_.CategoryTheory.ULift _root_.CommRingCat _root_.CategoryTheory.Over

variable {p : ℕ} [ThePrime p]
  {M : ModuleCat OFlat} {R : CommRingCat}
  (Ω : Type) [Field.{0} Ω] [Algebra R Ω] [Algebra Ω ℂ_[p]]

set_option backward.isDefEq.respectTransparency false

/-- Let `Ω` be a field in which `ℓ` is invertible and `D` a compared theory on tests over `Ω`
(`New.Variety.ComparedTheory`). Then `D.IsFiniteLerayHirsch` (the classes `D.comparison` form a
Leray–Hirsch basis and the total cohomology is finite) holds for `ℤ[X] = freeAb X` iff it holds for
`ℤ[X] / ℤ[U]` (`relFreeAb`), where `U = offClosedFibre X` is the part of `X` away from the special
fibre. Over a field `U` does not count: the maximal ideal of `Ω` is zero, so `U` has points only
over the zero ring. -/
lemma ComparedTheory.isFiniteLerayHirsch_freeAb_iff_relFreeAb {ℓ : ℕ} {Ω : Type} {C : Type 1}
    [Field Ω] [InvertsPrime Ω ℓ]
    [Category.{0, 1} C] {g : C ⥤ TestOver Ω} (D : ComparedTheory g) {X : TestOver Ω ⥤ Type 1} :
    D.IsFiniteLerayHirsch (freeAb X) ↔ D.IsFiniteLerayHirsch (relFreeAb (offClosedFibre X)) := by
  -- `D.IsFiniteLerayHirsch` is a closed class: it holds at zero objects, and along a short exact
  -- sequence it passes between the middle and the quotient when it holds for the subobject
  obtain ⟨h_zero, h_ses⟩ := D.isClosedClass_isFiniteLerayHirsch
  -- The maximal ideal of `Ω` is zero, so `offClosedFibre X` has points only over the zero ring and
  -- does not count.
  have h_sub : D.IsFiniteLerayHirsch (freeAb (offClosedFibre X).toFunctor) := by
    -- The empty subfunctor is locally everything: a ring with a point `y` has no maximal ideal.
    refine (D.isFiniteLerayHirsch_iff_of_isCohomEquiv (freeAb.map (Subfunctor.ι ⊥))
      fun _ zar ↦ ?_).mp (h_zero _ (freeAb.hom_ext nofun))
    refine (zar (U := .whisker (Y := (offClosedFibre X).toFunctor) ⊥ _)
      fun _ y _ hm ↦ ?_).isCohomEquiv
    refine (hm.ne_top (eq_top_mono ?_ y.prop)).elim
    simp only [IdealFamily.ofMaximalIdeal, IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot, bot_le]
  obtain ⟨w, h_exact⟩ := relFreeAb.shortExact (offClosedFibre X)
  exact h_ses ⟨_, _, w⟩ h_exact h_sub

omit [ThePrime p] [Algebra Ω ℂ_[p]] in
/-- Flat base change for the points of `Y_Ω` on test rings, for `Y` proper over `R`. Restriction
from all test rings to tests over `Ω` is bijective on cohomology (`isBijective_algToBaseChange`)
and commutes with base change (`baseChangeMap_pull`), and on tests over `Ω` flat base change holds
by `hasFlatBaseChange_algPointsOf`. -/
lemma hasFlatBaseChange_geomPoints [InvertsPrime Ω p] (Y : Over (Spec R)) [IsProper Y.hom] :
    HasFlatBaseChange (freeAb (testIncl ⋙ geomPoints R Ω Y)) := by
  -- the eight instance arguments of `HasFlatBaseChange` stay anonymous
  intro S T L _ _ _ _ _ _ _ _ Φ n
  exact (bijective_iff_of_comm_sq (baseChangeMap_pull (𝟙 _) _)
      (map_bijective bijective_id (isBijective_algToBaseChange Ω Y (moduleCoeff Φ) n))
      (by simpa using! isBijective_algToBaseChange ..)).2
    (hasFlatBaseChange_algPointsOf Ω Y ..)

end New.Variety

/-! ## Finite generation of p-adic cohomology and continuity of the Galois action -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.Periods
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The primitive comparison with period coefficients

The primitive comparison, passed from coefficients modulo `p` to period coefficients. For a `p`-adic
test `c` with ring `R`, let `L` be the ring of locally constant `𝔽_p`-valued functions on
`Spec R[1/p]` (for a test ring `A`, the same ring on `Spec A`; a `p`-adic test gives `A = R[1/p]`).
`New.Variety.primitiveMap` is the natural map of `O♭`-algebras from `O♭ ⊗ L` to the tilt `R♭`; on
`1 ⊗ L` it restricts to `locConstToTilt : L → R♭`, `ℓ ↦ primitiveMap (1 ⊗ ℓ)`. Let `S` be an
`A_inf`-algebra and `K` an `S`-algebra, and let `Ψ` be isomorphic (by `θ`) to the period
coefficients `c ↦ K ⊗ (S ⊗ W(R♭))^`, where `^` is `p`-adic completion.

* `New.Variety.primitivePeriodMap`: the natural map `K ⊗ W(L) → Ψ` induced by
  `New.Variety.primitiveMap`.
* `New.Variety.primitivePeriodMap_isBijective`: this map is bijective on cohomology under several
  conditions. `S` and `K` form a period ring pair, and `K` is flat over `S`. `N` and `N'` have flat
  base change. The cohomology of `N` with coefficients `ℤ_p` is finite over `ℤ_[p]`. The map that
  `New.Variety.primitiveMap` induces on the coefficients `b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪` is bijective on
  cohomology.
* `New.Variety.exists_primitive_period_comparison`: the same, in existential form.

Notions from other files:
* `New.Variety.CoeffCompBijective β α F`: the comparison of cohomology groups along `β` and `α` is
  bijective in every degree for the coefficients `F`.
* `New.Variety.HasFlatBaseChange N`: the cohomology of `N` commutes with flat extension of the
  coefficients.
* `New.Variety.IsPeriodRingPair`: `S` is `p`-torsion-free and `p`-complete, `p` divides the image of
  `ξ` in `S`, and `τ` is a unit in `K`.
* `New.Variety.almostCoeff`: for an `O♭`-module `N`, the functor `b ↦ b ⊗ N ⊗ 𝔪` on `O♭`-algebras,
  `𝔪` the maximal ideal of `O♭`.
* `New.Variety.oFlatLocConst`: the functor from test rings to `O♭`-algebras sending `A` to
  `O♭ ⊗_{𝔽_p} LC(A)`, `LC(A)` the locally constant functions `Spec A → 𝔽_p`.
* `New.Variety.ellAdicCoeff`: the coefficient `ℤ_ℓ` (here `ℓ = p`): a test ring `A` goes to the Witt
  vectors of the ring of locally constant functions `Spec A → 𝔽_ℓ`.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PadicTest _root_.TensorProduct.AlgebraTensorModule _root_.WittVector _root_.PadicInt _root_.ZMod _root_.GRHReadable.New.Variety.Comparison

variable {p : ℕ} [ThePrime p] {S : Type} [CommRing S] [Algebra Ainf S] [Algebra ℤ_[p] S]
  [IsScalarTower ℤ_[p] Ainf S] (b : Type*) [CommRing b] [Algebra (ZMod p) b]
  (K : Type) [CommRing K] [Algebra S K] [Module.Flat S K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] S K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ)

attribute [local instance] GRHReadable.New.Variety.instAlgebraPadicInt_solutions
attribute [local instance] GRHReadable.New.Variety.instIsScalarTowerPadicIntZMod_solutions
/-- Let `S` be an `A_inf`-algebra, `A` a test ring and `L` the ring of locally constant functions
`Spec A → 𝔽_p`. The map `S ⊗ W(L) → S ⊗ W(O♭ ⊗ L)` (`wittLocConstBaseChange`) is bijective
modulo `p`: followed by a reduction `q` modulo `p` of the target (`IsReductionMod p q`: `q` onto,
with kernel the multiples of `p`), it is a reduction modulo `p` of the source. -/
lemma IsReductionMod.comp_wittLocConstBaseChange {p : ℕ} [ThePrime p] {S : Type} [CommRing S]
    [Algebra Ainf S] [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] (A : TestRing)
    {Y : Type} [AddCommGroup Y]
    {q : (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S).obj A →+ Y} (hq : IsReductionMod p q) :
    IsReductionMod p (q ∘ (wittLocConstBaseChange S).app A) := by
  -- The zeroth Witt coordinates reduce the source to `S ⊗ B` and the target to `S ⊗ (O♭ ⊗ B)`,
  -- where `B` is the ring of locally constant functions; the isomorphism `E` identifies the two.
  have h_perfect : PerfectRing (oFlatLocConst.obj A) p :=
    (isPerfectTorsionFree_oFlatLocConst A).1
  let B : CommAlg (ZMod p) := locConstAlg.obj A.obj
  -- `g` takes the zeroth Witt coordinate.
  let g : (wittLocConst p).obj A →ₐ[ℤ_[p]] B :=
    ⟨constantCoeff, fun _ ↦ congrArg (algebraMap _ _) (cast_id p _)⟩
  let f : Ainf →ₗ[Ainf] OFlat := Algebra.linearMap Ainf OFlat
  have h_tower : IsScalarTower ℤ_[p] Ainf OFlat := .of_compHom ..
  have h_compatible : CompatibleSMul ℤ_[p] (ZMod p) OFlat B :=
    .of_algebraMap_surjective _ _ (ringHom_surjective _)
  have h_source : IsReductionMod p (g.toLinearMap.lTensor S) :=
    (isReductionMod_constantCoeff_and_isCompleteTorsionFree (ZMod p) _).left.lTensor
  have h_target : IsReductionMod p ((wittConstCoeff (oFlatLocConst.obj A)).lTensor S) :=
    (isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat _).left.lTensor
  -- `A_inf ⊗ B = O♭ ⊗ B` over `ℤ_[p]`, because `p` kills `B` and `f` is reduction modulo `p`.
  have hf_bij : Function.Bijective (rTensor ℤ_[p] B f) :=
    (isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat _).left.bijective_rTensor
      (f.restrictScalars ℤ_[p])
      (ZModModule.char_nsmul_eq_zero p)
  let E : S ⊗[ℤ_[p]] B ≃ₗ[S] S ⊗[Ainf] (OFlat ⊗[ZMod p] B) :=
    (cancelBaseChange ℤ_[p] Ainf S S B).symm ≪≫ₗ congr (.refl S S)
      (.ofBijective (rTensor ℤ_[p] B f) hf_bij ≪≫ₗ
        equivOfCompatibleSMul (ZMod p) ℤ_[p] Ainf OFlat B)
  -- The map followed by the reduction of the target is the reduction of the source followed by `E`.
  have h_square :
      (wittConstCoeff (oFlatLocConst.obj A)).baseChange S ∘ₗ
          ((wittLocConstBaseChange S).app A).hom.toLinearMap =
        E.toLinearMap ∘ₗ g.toLinearMap.baseChange S := by
    refine ext fun a x ↦ ?_
    -- On `a ⊗ x` both sides are pure tensors `s ⊗ (t ⊗ u)`; compare the factors.
    change _ ⊗ₜ (_ ⊗ₜ _) = _ ⊗ₜ (_ ⊗ₜ _)
    congr 1
    · simp
    · congr 1
      simp [f]
  -- `baseChange S` and `lTensor S` are the same function.
  have h_comp :
      (wittConstCoeff (oFlatLocConst.obj A)).lTensor S ∘ (wittLocConstBaseChange S).app A =
        E ∘ g.toLinearMap.lTensor S :=
    congrArg DFunLike.coe h_square
  exact hq.comp_of_exact_of_comp
    (π := ((wittConstCoeff (oFlatLocConst.obj A)).lTensor S).toAddMonoidHom) h_target.right
    (by
      rw [LinearMap.toAddMonoidHom_coe, h_comp]
      exact ⟨E.surjective.comp h_source.left, fun x ↦ E.map_eq_zero_iff.trans (h_source.right x)⟩)

/-- The primitive comparison with period coefficients. Let `p` be a prime, `(S, K)` a period ring
pair (`S` an `A_inf`-algebra, `K` a flat `S`-algebra), `θ` an isomorphism from
`c ↦ K ⊗ (S ⊗ W(R♭))^` to `Ψ : PadicTest ⥤ ModuleCat K`, and `α : N' ⟶ genericTest ⋙ N` the map that
compares cohomology over `p`-adic tests with cohomology over test rings. Suppose that `N` and `N'`
have flat base change, that each `H N ellAdicCoeff n` (the `n`-th cohomology of `N` with
coefficients `ℤ_p`) is finite over `ℤ_[p]`, and that `primitiveMap` is bijective on cohomology along
`α` for the coefficients `almostCoeff (O♭ ⊗ S)` (`CoeffCompBijective`). Then
`primitivePeriodMap K θ`, viewed by `ofModuleHom genericTest` as a map of coefficients, is bijective
on cohomology along `α`, in every degree. -/
lemma primitivePeriodMap_isBijective {p : ℕ} [ThePrime p] {S : Type} [CommRing S] [Algebra Ainf S]
    [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] (K : Type) [CommRing K] [Algebra S K]
    [Module.Flat S K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] S K] {Ψ : PadicTest ⥤ ModuleCat K}
    (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (hS : IsPeriodRingPair p S K)
    {N : AbFunctor TestRing} {N' : AbFunctor PadicTest} {α : N' ⟶ genericTest ⋙ N}
    (hN : HasFlatBaseChange N) (hN' : HasFlatBaseChange N')
    (h_finite : ∀ n : ℕ, Module.Finite ℤ_[p] (H N ellAdicCoeff n))
    (h_primitive : CoeffCompBijective primitiveMap α (almostCoeff (OFlat ⊗[Ainf] S))) :
    (ofModuleHom genericTest (primitivePeriodMap K θ)).IsBijective α := by
  -- The map is the composite of the isomorphism `wittLocConstCancelIso`, of
  -- `wittLocConstToPeriodAlg`, of the map induced by `primitiveMap`, and of `θ`. The second is
  -- bijective on cohomology because it is bijective modulo `p` and the cohomology is finite, the
  -- third by the hypothesis on `primitiveMap`.
  -- `S` is torsion-free over `ℤ_[p]`: a nonzero `t = u p ^ v` divides a power of `p`.
  have h_dvd_pow {t : ℤ_[p]} (ht : t ≠ 0) : t ∣ (p : ℤ_[p]) ^ t.valuation :=
    (unitCoeff_spec ht).dvd.trans (Units.mul_left_dvd.mpr dvd_rfl)
  have h_torsionFree : Module.IsTorsionFree ℤ_[p] S :=
    isTorsionFree_of_dvd_pow hS.isSMulRegular_natCast fun ht ↦ ⟨_, h_dvd_pow ht⟩
  have h_padic : IsCompleteTorsionFree ℤ_[p] :=
    { regular := .of_ne_zero NeZero.out
      complete := by
        rw [← maximalIdeal_eq_span_p]
        infer_instance }
  have h_witt (A : TestRing) : IsCompleteTorsionFree ((wittLocConst p).obj A) :=
    isCompleteTorsionFree_wittVector (ZMod p) (locConstAlg.obj A.obj)
  have h_period (A : TestRing) : IsCompleteTorsionFree ((oFlatLocConst ⋙ periodAlg S).obj A) :=
    isCompleteTorsionFree_completion
      (isSMulRegular_tensor_witt hS.regular (isPerfectTorsionFree_oFlatLocConst A))
  have h_mod (A : TestRing) {Y : Type} [AddCommGroup Y]
      (q : (asModules (oFlatLocConst ⋙ periodAlg S)).obj A →+ Y) (hq : IsReductionMod p q) :
      IsReductionMod p (q ∘ (wittLocConstToPeriodAlg S).app A) :=
    (IsReductionMod.comp_algebraMap hq).comp_wittLocConstBaseChange A
  -- The cohomology with coefficients `ℤ_p` has finite rank, by `h_finite`.
  have h_rank (n : ℕ) : Module.rank ℤ_[p] (H N ellAdicCoeff n) < Cardinal.aleph0 :=
    have : Module.Finite ℤ_[p] (H N ellAdicCoeff n) := h_finite n
    Module.rank_lt_aleph0 ℤ_[p] (H N ellAdicCoeff n)
  have h_completion :
      (ofModuleHom (Φ := asModules (wittLocConst p) ⋙ tensorWith S S) (𝟭 TestRing)
        (wittLocConstToPeriodAlg S)).IsBijective (𝟙 N) :=
    hN.isBijective_of_isReductionMod (Θ := wittLocConst p) h_padic hS.isCompleteTorsionFree h_witt
      irreducible_p (X := oFlatLocConst ⋙ periodAlg S) (wittLocConstToPeriodAlg S)
      (fun n _ ↦ h_rank n) h_period h_mod
  have h_completion_tensor :
      CoeffCompBijective (Ψ := asModules (wittLocConst p) ⋙ tensorWith S S) (φ := 𝟭 TestRing)
        (wittLocConstToPeriodAlg S) (𝟙 N) (tensorWith K K) :=
    (h_completion.baseChangeMap_bijective_iff hN).mp
      (hN S K K (asModules (oFlatLocConst ⋙ periodAlg S)))
  have h_primitive_tensor :
      CoeffCompBijective primitiveMap α (asModules (periodAlg S) ⋙ tensorWith K K) :=
    h_primitive.periodAlg_of_almostCoeff hN hS (fun G ↦ hN' S K K (tilt ⋙ G))
      isPerfectTorsionFree_oFlatLocConst isPerfectTorsionFree_tilt
  have h_composite :
      (ofModuleHom (Φ := (asModules (wittLocConst p) ⋙ tensorWith S S) ⋙ tensorWith K K) genericTest
        (whiskerLeft genericTest (whiskerRight (wittLocConstToPeriodAlg S) (tensorWith K K)) ≫
          whiskerRight primitiveMap (asModules (periodAlg S) ⋙ tensorWith K K))).IsBijective α :=
    -- `(… :)`: the composite of the two comparisons is this one only after unfolding.
    (h_completion_tensor.trans h_primitive_tensor rfl :)
  -- The isomorphisms `wittLocConstCancelIso` and `θ` do not affect bijectivity; the square
  -- commutes by the definition of `primitivePeriodMap`.
  refine (isBijective_iff_of_coeff_iso
    (whiskerRight (wittLocConstCancelIso p S K).hom (moduleCoeff (𝟭 (ModuleCat K))))
    (isoWhiskerRight θ (moduleCoeff (𝟭 (ModuleCat K)))).inv ?_).mpr h_composite
  exact (isoWhiskerRight θ (moduleCoeff (𝟭 (ModuleCat K)))).eq_comp_inv.mpr rfl

/-- The primitive comparison in existential form. For a period ring pair `(S, K)` and an isomorphism
`θ` from `c ↦ K ⊗ (S ⊗ W(R♭))^` to `Ψ : PadicTest ⥤ ModuleCat K` (`R` the ring of the test `c`),
there is a natural map `γ : K ⊗ W(L) → Ψ` (`L`: locally constant `Spec R[1/p] → 𝔽_p`) with
`γ (a ⊗ x) = θ (a ⊗ (1 ⊗ x'))`, `x'` the image of `x` under the Witt vector map of `locConstToTilt`;
`γ` is bijective on cohomology under the conditions of `primitivePeriodMap_isBijective`. -/
lemma exists_primitive_period_comparison {p : ℕ} [ThePrime p] {S : Type} [CommRing S]
    [Algebra Ainf S] [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] (K : Type) [CommRing K]
    [Algebra S K] [Module.Flat S K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] S K]
    {Ψ : PadicTest ⥤ ModuleCat K} (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ)
    (hS : IsPeriodRingPair p S K) :
    ∃ γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ,
      (∀ (c : PadicTest) (a : K) (x : (wittLocConst p).obj (genericTest.obj c)),
        γ.app c (a ⊗ₜ x) =
          θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
            (WittVector.map (locConstToTilt.app c).hom.toRingHom x))) ∧
      ∀ {N : AbFunctor TestRing} {N' : AbFunctor PadicTest} {α : N' ⟶ genericTest ⋙ N},
        HasFlatBaseChange N → HasFlatBaseChange N' →
        (∀ n : ℕ, Module.Finite ℤ_[p] (H N ellAdicCoeff n)) →
        CoeffCompBijective primitiveMap α (almostCoeff (OFlat ⊗[Ainf] S)) →
        (ofModuleHom genericTest γ).IsBijective α :=
  ⟨primitivePeriodMap K θ, primitivePeriodMap_app_tmul K θ, primitivePeriodMap_isBijective K θ hS⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.HeckeData
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke elements in group rings, marked triples, local terms and neat levels

Hecke operators for a group `G` with a subgroup `K` are realised inside the group ring `k[G]`, so
they act on every representation of `G` without convolution. With this, the file sets up the data
for counting fixed points of Hecke correspondences for a CM field `E` over K₀ = ℚ(√-d₀). A rigidity
result for frames then shows that the objects counted have no automorphisms at deep level: levels
inside a large place are neat.

## Main definitions and results

* `New.Variety.fixedToEigen`: the elements that send `K`-fixed vectors to eigenvectors of a
  subgroup, in every representation.
* `New.Variety.MarkedTriple`, `New.Variety.countTerm`: triples (coset, rational matrix, mark) and
  the term that an orbit of triples contributes; `New.Variety.IsRegularHecke`: only separable
  matrices contribute.
* `New.Variety.IsSafe`, `New.Variety.invHeckeIsogeny`, `New.Variety.heckeSum`: the safe split places
  and the Hecke elements that appear in the congruence relation.
* `New.Variety.localTerm`: the local term of a fixed point, a polynomial whose coefficients are
  built from the roots of the characteristic polynomial.
* `New.Variety.IsSignedFrameFor.similitude_and_root_norm`: an automorphism scales the form, and its
  eigenvalues have equal moduli.
* `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`: if such an automorphism is congruent to
  `1` modulo an ideal of large norm, it is `1`.
* `New.Variety.eventually_isNeat`: hence levels inside a large place are neat.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K; for χ = 1, the K-fixed vectors.
* `New.ofSplitPlace`: For a split place w, the homomorphism sending g in GL_n(E_w) to the unitary
  finite adelic matrix with component g at w and 1 off w, w̄.
* `New.Variety.GU`: The unitary similitudes: the frames of the scalar forms `c • 1`, `c > 0`
  rational. `New.Variety.GUPlus`: those whose inverse has integral entries.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.stdLevel` is its subgroup of integral points, `New.stdSpace E n` the definite space with form
  `1`.
* `New.basicCosetRep U`: for a subspace U of k_wⁿ of dimension r (k_w the residue field at w), a
  chosen g in GL_n(E_w) with g and ϖg⁻¹ integral, det g of valuation r, and U the kernel of the
  reduction of g.
* `New.levelOf w H`: the elements of `New.stdLevel` whose reductions modulo the places `w i` lie in
  `H`; `New.classAut Γ K g`: the stabiliser Γ ∩ gKg⁻¹ of the coset gK.

## Relation to the literature

Known; see `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.TowerExistence` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `New.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `New.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `New.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

section HeckeData

open _root_.NumberField _root_.Cardinal _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Module _root_.Matrix.GeneralLinearGroup _root_.Prod _root_.MulAction

variable (E : Type) [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {d d₀ : ℕ} [Fact (d % 4 = 3)]

namespace New.Variety

variable {E : Type}
  [Field.{0} E]
  [CMBase E]
  {n : Type}
  [Fintype.{0} n]
  [DecidableEq n]
  (t : E →+* ℂ)
  {ν : ℕ}
  (α : Fin ν → 𝓞 E)
  (P : E[X])
  (μ : ℂ)
  (k : Type*)
  [CommRing k]
  (𝔑 : 𝓞 E)

lemma markedReflection_eq_aeval (y : GL n E) (i : n) :
    markedReflection y i = aeval (y.val.map (Φ v₀))
      (Lagrange.interpolate Finset.univ (numberedRoots (Φ v₀) y.val.charpoly)
        fun j : n ↦ if j = i then 1 else -1) := by
  simp [markedReflection, eigenReflection]

/-! ### Split places and the Hecke elements of the congruence relation -/

/-! ### The local term -/

end New.Variety

end HeckeData

/-!
## Rigidity of frames, neat levels and free action

Rigidity of frames, used to show that the objects counted have no automorphisms at deep level. A
matrix `x` over the finite adeles of the CM field `E` is a frame for the form `β`
(`New.Variety.IsFrameFor`) if `xᴴ β x` is the scalar matrix of a unit of `Ô ℚ`.
`New.Variety.IsSignedFrameFor x ℓ β` adds that `β` is positive definite at the infinite places other
than the base place `v₀`, and `β * ℓ` is so at `v₀`. `New.Variety.ratConj y ℓ` is `ℓ` conjugated by
the image of `y` under `Φ v₀`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.MarkedPairs
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Eigenline reflections of a separable matrix, and the term of the count at a marked triple

Invariance properties of the terms of the point count `New.Variety.countTerm`, a function on
GL_n(E)-orbits of triples (coset xK, rational matrix y, index μ of a root), the type
`MarkedTriple (levelGU n 𝔑) n`.

* `New.Variety.isReflection_markedReflection` and
  `New.Variety.exists_eq_markedReflection_iff_of_ratConj_eq` (bundled as
  `New.Variety.isReflection_markedReflection_and_exists_eq_iff`): for y with separable
  characteristic polynomial, the matrices `New.Variety.markedReflection y i` are reflections, and
  each reflection that commutes with y equals exactly one of them.
* `New.Variety.countTerm_mk`: the term of an orbit may be computed at any representative.
* `New.Variety.finsum_countTerm_eq_sum`: the weighted count as a finite sum over the support of the
  count of weight 1.

`New.Variety.IsReflection J` says J = u wᵀ - 1 with w · u = 2. `New.Variety.ratConj z` conjugates by
Φ_{v₀}(z), the image of z in GL_n(ℂ) under the fixed embedding Φ v₀ : E → ℂ used throughout.
`New.Variety.IsSignedFrame x J` says that x is a frame for a rational form whose signature is given
by J.

Notions from other files:
* `New.Variety.heckeAlgebra`: the Hecke algebra of level K(𝔑): the subalgebra of elements ∑ a_g [g]
  of ℂ[GL_n(𝔸_f)] that are supported on `GUPlus E n` and whose function ∑ a_g 1_{gK} is left
  K(𝔑)-invariant.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.toFinGL`: The diagonal embedding of GL_n(E) in GL_n of the finite adeles of E.
* `New.Variety.heckeCosetFn f`: for f = ∑ a_g [g] in the Hecke algebra, the function ∑ a_g 1_{gK} on
  the cosets of the level `K`.
* `New.Variety.eigenReflection ε y μ`: if `ε` holds, the matrix `New.Variety.markedReflection y μ`,
  a polynomial in Φ_{v₀}(y) that is `1` on the eigenline of the `μ`-th listed root of the
  characteristic polynomial and `-1` on the other eigenlines; if `ε` fails, the identity.

## Relation to the literature

Known; see `Lib.Shimura.Transfer.WeightOccurs` and `Lib.Shimura.TraceFormula.MarkedDefiniteSums` for
sources.
-/

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Lagrange _root_.MulAction _root_.Quotient _root_.MulAction.Quotient _root_.ConjAct

namespace New.Variety

variable {E n : Type}
  [Field E]
  [CMBase E]
  [Fintype n]
  [DecidableEq n]
  {x g : GL n (𝔸f E)}
  {ℓ : Matrix n n ℂ}
  {y : GL n E}
  {𝔑 : 𝓞 E}

/-- For `y` with separable characteristic polynomial, some `k` conjugates the diagonal matrix of
the listed roots `numberedRoots (Φ v₀) _` of that polynomial to Φ_{v₀}(y), and the diagonal matrix
with `1` at `i` and `-1` elsewhere to `markedReflection y i`, for every `i`. -/
lemma exists_conj_diagonal_markedReflection (hy_sep : y.val.charpoly.Separable) :
    ∃ k : GL n ℂ,
      y.val.map (Φ v₀) = toConjAct k • diagonalAlgHom ℂ (numberedRoots (Φ v₀) y.val.charpoly) ∧
      ∀ i : n, markedReflection y i = toConjAct k • (diagonal (Pi.single i 2) - 1) := by
  set ρ : n ↪ ℂ := numberedRoots (Φ v₀) y.val.charpoly
  obtain ⟨k, hk⟩ : IsConj (diagonal ρ) (y.val.map (Φ v₀)) :=
    isConj_diagonal_of_isRoot_charpoly (isRoot_numberedRoots hy_sep _)
  have hy_diag : y.val.map (Φ v₀) = toConjAct k • diagonalAlgHom ℂ ρ := by
    simp [units_smul_def, hk.eq]
  refine ⟨k, hy_diag, fun i ↦ ?_⟩
  -- The Lagrange polynomial takes the value `±1` at each listed root.
  have h_eval : aeval (ρ : n → ℂ) (interpolate univ ρ fun j : n ↦ if j = i then 1 else -1) =
      fun j : n ↦ Pi.single i (2 : ℂ) j - 1 := by
    ext j
    simp only [aeval_pi_apply, coe_aeval_eq_eval, eval_interpolate_univ_node]
    grind
  rw [markedReflection_eq_aeval, hy_diag, aeval_smul, aeval_algHom_apply, h_eval,
    diagonalAlgHom_apply, ← diagonal_one, diagonal_sub]

/-- For `y` with separable characteristic polynomial, `markedReflection y i` is a reflection (a
matrix `u wᵀ - 1` with `w ⬝ᵥ u = 2`). It is the polynomial in Φ_{v₀}(y) that is `1` on the
eigenline of the `i`-th listed root `numberedRoots (Φ v₀) _ i` of the characteristic polynomial and
`-1` on the other eigenlines. -/
lemma isReflection_markedReflection (hy_sep : y.val.charpoly.Separable) (i : n) :
    IsReflection (markedReflection y i) := by
  obtain ⟨k, h_eig⟩ : ∃ k : GL n ℂ,
      markedReflection y i = toConjAct k • (diagonal (Pi.single i 2) - 1) :=
    (exists_conj_diagonal_markedReflection hy_sep).imp fun k ⟨_, h_eig⟩ ↦ h_eig i
  -- Take for `u` the `i`-th basis vector and for `w` twice that vector.
  have h_uw : diagonal (Pi.single i 2) = vecMulVec (Pi.single i (1 : ℂ)) (Pi.single i 2) := by
    ext a b
    grind [vecMulVec_apply, diagonal_apply]
  rw [h_eig, h_uw, units_smul_def, ofConjAct_toConjAct]
  exact IsReflection.conj k ⟨Pi.single i 1, Pi.single i 2, by simp, rfl⟩

/-- Let `y` have separable characteristic polynomial, and let `J` be a reflection fixed by
conjugation with Φ_{v₀}(y). Then `J` equals `markedReflection y i` for exactly one `i`, and
Φ_{v₀}(y) acts on the image of `J + 1` by the `i`-th listed root `numberedRoots (Φ v₀) _ i` of its
characteristic polynomial. -/
lemma exists_eq_markedReflection_iff_of_ratConj_eq (hy_sep : y.val.charpoly.Separable)
    {J : Matrix n n ℂ} (hJ : IsReflection J) (h_fix : ratConj y J = J) :
    ∃ i : n, y.val.map (Φ v₀) * (J + 1) = numberedRoots (Φ v₀) y.val.charpoly i • (J + 1) ∧
      ∀ j : n, J = markedReflection y j ↔ i = j := by
  -- Diagonalise: Φ_{v₀}(y) = k • diagonal ρ with distinct `ρ i`; then `markedReflection y i` is
  -- `k • (2 e_i e_iᵀ - 1)`. A reflection `k • (u wᵀ - 1)` that commutes with `k • diagonal ρ` has
  -- `u wᵀ` diagonal, so `u wᵀ = 2 e_i e_iᵀ` for one `i`.
  set ρ : n ↪ ℂ := numberedRoots (Φ v₀) y.val.charpoly
  obtain ⟨k, hy_diag, h_eig⟩ : ∃ k : GL n ℂ, y.val.map (Φ v₀) = toConjAct k • diagonalAlgHom ℂ ρ ∧
      ∀ i : n, markedReflection y i = toConjAct k • (diagonal (Pi.single i 2) - 1) :=
    exists_conj_diagonal_markedReflection hy_sep
  -- In the basis `k` the reflection `J` is `u wᵀ - 1` with `w ⬝ᵥ u = 2`.
  obtain ⟨u, w, h_dot, hJ_uw⟩ : IsReflection ((toConjAct k)⁻¹ • J) := by
    simpa [units_smul_def] using hJ.conj k⁻¹
  obtain rfl : J = toConjAct k • (vecMulVec u w - 1) := inv_smul_eq_iff.mp hJ_uw
  -- As `J` is fixed, `diagonal ρ` commutes with `u wᵀ`; so `u a * w b = 0` for `a ≠ b`.
  have h_comm : diagonal ρ * vecMulVec u w = vecMulVec u w * diagonal ρ := by
    rw [ratConj, units_smul_def, ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul] at h_fix
    simpa [hy_diag, ← smul_mul', mul_sub, sub_mul, smul_left_cancel_iff] using h_fix
  have h_diag (a b : n) : a = b ∨ u a = 0 ∨ w b = 0 := by
    have h_entry : ρ a * (u a * w b) = u a * w b * ρ b := by
      simpa [diagonal_mul, mul_diagonal, vecMulVec_apply] using congrFun₂ h_comm a b
    have h_prod : (ρ a - ρ b) * (u a * w b) = 0 := by linear_combination h_entry
    simpa [sub_eq_zero] using h_prod
  -- Some term `w i * u i` of `w ⬝ᵥ u = 2` is not zero; by `h_diag`, `u` and `w` vanish off `i`.
  obtain ⟨i, -, h_wu_ne⟩ := exists_ne_zero_of_sum_ne_zero (h_dot.trans_ne two_ne_zero)
  have h_off (b : n) (hb : b ≠ i) : w b * u b = 0 := by grind [h_diag b i]
  have h_wu_two : w i * u i = 2 := by rw [← h_dot, dotProduct, Fintype.sum_eq_single i h_off]
  have h_uw : vecMulVec u w = diagonal (Pi.single i 2) := by
    ext a b
    grind [vecMulVec_apply, diagonal_apply]
  rw [h_uw]
  refine ⟨i, ?_, fun j ↦ ?_⟩
  · -- `J + 1 = k • diagonal (Pi.single i 2)`, on which Φ_{v₀}(y) acts by `ρ i`.
    have h_ρ : diagonal ρ * diagonal (Pi.single i (2 : ℂ)) = ρ i • diagonal (Pi.single i 2) := by
      simp +contextual [← diagonal_smul, Pi.single_apply]
    simp [smul_sub, hy_diag, ← smul_mul', h_ρ, smul_comm (ρ i)]
  · rw [h_eig, smul_left_cancel_iff, sub_left_inj, diagonal_injective.eq_iff]
    exact ⟨fun h ↦ by simpa [Pi.single_apply] using congrFun h i, fun h ↦ by rw [h]⟩

/-- For `y` with separable characteristic polynomial, each `markedReflection y i` is a reflection
(`isReflection_markedReflection`), and a reflection `J` fixed by conjugation with Φ_{v₀}(y) equals
`markedReflection y i` for exactly one `i`, whose eigenline contains the image of `J + 1`
(`exists_eq_markedReflection_iff_of_ratConj_eq`). -/
lemma isReflection_markedReflection_and_exists_eq_iff (hy_sep : y.val.charpoly.Separable) :
    (∀ i : n, IsReflection (markedReflection y i)) ∧
    ∀ J : Matrix n n ℂ, IsReflection J → ratConj y J = J →
      ∃ i : n, y.val.map (Φ v₀) * (J + 1) = numberedRoots (Φ v₀) y.val.charpoly i • (J + 1) ∧
        ∀ j : n, J = markedReflection y j ↔ i = j :=
  ⟨isReflection_markedReflection hy_sep, fun _ hJ h_fix ↦
    exists_eq_markedReflection_iff_of_ratConj_eq hy_sep hJ h_fix⟩

end New.Variety
end GRHReadable
end


