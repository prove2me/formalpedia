-- Prove2me | Definitions.hex_ef.hex_4a.Def_GRHReadableT072
-- name    : GRHReadableT072
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:25:05.676422+00:00
-- url     : https://prove2.me/theorems/ef4a75e0-c45e-5e5f-8cab-a99de5352cd2
-- title:
--   Definitions bundle GRHReadableT072 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 42 declarations of that development: 11 definitions, 2 inductive types or structures and 29 theorems. The definitions and types are `GRHReadable.New.Variety.HodgeTatePair.contractionCocycle`, `GRHReadable.New.Variety.HodgeTatePair.contractionPow`, `GRHReadable.New.Variety.HodgeTatePair.formCoeff`, `GRHReadable.New.Variety.HodgeTatePair.pairAlg`, `GRHReadable.New.Variety.HodgeTatePair.toHodgeTest`, `GRHReadable.New.Variety.HodgeTatePair.toSqZero`, `GRHReadable.New.Variety.IsCoincidenceSet`, `GRHReadable.New.Variety.IsEtaleProjection`, `GRHReadable.New.Variety.IsGenericChart`, `GRHReadable.New.Variety.PairH`, `GRHReadable.New.Variety.PairH.map`, `GRHReadable.New.Variety.hodgeTateMap`, `GRHReadable.New.Variety.thickeningOver.mulMu`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Hodge.FixedPointFormula`, `Lib.Cohomology.PointClass.LinearIndependence`, `Lib.PadicComparison.CrystallineFrobenius`, `Lib.PadicComparison.HodgeTate.GenericFibre`, `Lib.PadicComparison.HodgeTate.Map`.
--
--   **Imports.** It imports the bundles `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT048`, `GRHReadableT055`, `GRHReadableT056`, `GRHReadableT057` and `GRHReadableT058` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT086`, `GRHReadableT087` and `GRHReadableT088`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_79.hex_da.Def_GRHReadableT055
import Definitions.hex_8f.hex_99.Def_GRHReadableT056
import Definitions.hex_f2.hex_8b.Def_GRHReadableT057
import Definitions.hex_1b.hex_a9.Def_GRHReadableT058

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.FixedPointFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeffActionPadicTestGenericCoeff _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.isSeparatedFunctor_algPointsOf _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.SqZeroExt end GRHReadable.New.Variety.SqZeroExt
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Reduced coincidences and the fixed point formula in Hodge cohomology

Let `W`, `X` be functors from `k`-algebras to sets (`New.Variety.CommAlg k ⥤ Type 1`), standing for
schemes, and let `u c : W ⟶ X` be two maps. A coincidence is a point `x` of `W` with `c x = u x`.
The file proves the fixed point formula in Hodge cohomology `Hdg^d(W)`, that is
`HodgeH (freeAb.obj W) d`, computed on square-zero extensions `A ⊕ M`: a pulled-back diagonal class
is a sum of point classes `New.Variety.pointClass d w` over the coincidences, weighted by Jacobian
determinants. If `k` is algebraically closed, `X` is separated, every `k[ε]`-valued coincidence is
constant and finitely many charts of `W` contain all field-valued coincidences, then the
coincidences form a finite set of rational points, which carry these local terms.

## Main definitions and results

* `New.Variety.ConstIfCoincident`, `New.Variety.IsCoincidenceSet`: reduced coincidences, and a
  finite set of rational points that lists them all.
* `New.Variety.HasJacobianRatio`: the local term, the determinant of `(t du - dc) (du - dc)⁻¹`.
* `New.Variety.IsTangentPoly.hasJacobianRatio_eval_div`: a tangent polynomial `P` with `P 1 ≠ 0`
  gives this term as `P t / P 1`; by `New.Variety.IsTangentPoly.constIfCoincident` the coincidences
  at that point are then reduced.
* `New.Variety.scaledGraph`: the graph of `(u, c)` twisted by the scaling of `M` by `t` in the first
  factor.
* `New.Variety.exists_diagonal_local_terms`: the class `δ` of the diagonal, pulled back along this
  twisted graph, is `∑ n w • pointClass d w` over the coincidences `w` of `u` and `c`, where `n w`
  is the determinant of a matrix `N` with `t du - dc = N (du - dc)` at `w`
  (`New.Variety.HasJacobianRatio`).
* `New.Variety.IsPointSum.cup_pointClass`: the external product of the class of a point of `X` and
  the class of a point of a curve is the class of the product point.

Notions from other files:
* `New.Variety.HodgeH`: Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q
  from (A, M) ↦ N(A ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.
* `New.Variety.symbolClass`: The Grothendieck symbol [dT/T] in Hdg^d(𝔸^d, 𝔸^d ∖ 0); its pull-back
  along a tuple f of functions is the symbol [df/f].
* `New.Variety.IsPointSum`: A relative class has multiplicity n z at each z in s: on some chart
  containing z it restricts to n z times the symbol [dg / g] of functions g that cut out z.
* `New.Variety.IsTangentPoly`: at a point `y ∈ W(k)`, the tangent map `dc` on the tangent space of
  dimension `d` is injective, `du = dc ∘ B`, and `P t = P 0 * det (1 - t B)`.
* `New.Variety.HasAtlas`: X is separated and has finitely many charts, each with exactly d étale
  coordinates, that contain every field-valued point.
* `New.Variety.offPoints`: for a set s of k-points of X, the subfunctor of the points none of whose
  values in fields comes from s.
* `New.Variety.exteriorAlg`, `CategoryTheory.Functor.mulPairing`: the exterior algebra ⋀_A M of a
  pair (A, M), and the pairing given by its multiplication (the wedge product of coefficients in the
  cup product).
* `New.Variety.freeAb.prod`: for set-valued functors X, Y, the map ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y], [(x,
  y)] ↦ [x] ⊗ [y].

## Relation to the literature

Known result: the fixed point formula in Hodge cohomology, with local terms computed by
Grothendieck symbols. Here the setting is characteristic 0 and smooth separated varieties with a
finite atlas, with cohomology taken as Ext of functors. The class of the diagonal and Künneth
surjectivity for X×X are not proved here; they come from `exists_diagonal_class` and `kunneth` in
other files. Here the point classes are multiplied for a product with a curve, and the pull-back of
the diagonal class along reduced coincidences is given as a weighted sum of point classes. Source:
Stacks Project, tags 0BEC (Künneth) and 0G82 (Gysin maps); A. Chatzistamatiou, K. Rülling, Higher
direct images of the structure sheaf in positive characteristic, Algebra & Number Theory 5 (2011)
693-775, sections 2-3; V. Srinivas, Gysin maps and cycle classes for Hodge cohomology, Proc. Indian
Acad. Sci. Math. Sci. 103 (1993) 209-247; Hartshorne, Residues and Duality (1966) III.9 for the
symbol.

See also `Lib.Cohomology.WoodsHole` and `Lib.Cohomology.PointClass.LinearIndependence`.
-/

namespace New.Variety

/-!
## Reduced coincidences and their Jacobian determinants

A chart `New.Variety.EtaleChart d X` is an affine open of `X` with `d` étale coordinates, given by a
ring `R` and a point of `X` in `R`; its locus `New.Variety.EtaleChart.locus` is the open subfunctor
of the points that come from `R`. Tangent vectors are `k[ε]`-points; `New.Variety.SqZeroExt.fst` is
the map `k ⊕ M → k` (so `k[ε] → k`) and `New.Variety.structureMap` the structure map of a
`k`-algebra.
-/

section IsolatedCoincidences

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.CommAlgCat _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.TrivSqZeroExt _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Variety.SqZeroExt _root_.CategoryTheory.NatTrans _root_.DualNumber _root_.Module _root_.Matrix.Module

variable {k E : Type} {d : ℕ} [Field k] {W X : CommAlg k ⥤ Type 1} [Field E] [Algebra E k]

/-- The finite set `s` of `k`-points of `W` is the set of coincidences of the maps `u c : W ⟶ X`,
and these are reduced: every `k[ε]`-valued coincidence is constant, every point of `s` is a
coincidence, and every field-valued coincidence comes from a point of `s`. -/
def IsCoincidenceSet (u c : W ⟶ X) (s : Finset (W.obj (CommAlgCat.of k k))) : Prop :=
  (∀ x : W.obj (CommAlgCat.of k k[ε]), ConstIfCoincident u c x) ∧
  (∀ w ∈ s, c.app (CommAlgCat.of k k) w = u.app (CommAlgCat.of k k) w) ∧
  ∀ K : CommAlg k, IsField K → ∀ x : W.obj K, c.app K x = u.app K x →
    ∃ w ∈ s, x = W.map structureMap w

/-- Let `k` be algebraically closed, `X` separated (`IsSeparatedFunctor X`) and `u c : W ⟶ X` two
maps. Suppose that every `k[ε]`-valued coincidence of `u` and `c` is constant (`h_red`) and that
finitely many charts `a i` of `W`, affine opens with `d` étale coordinates, contain all
field-valued coincidences (`h_cover`). Then there is a finite set `s` of `k`-points of `W` with
`IsCoincidenceSet u c s`: the coincidences are the points of `s`, and they are reduced. -/
lemma exists_isCoincidenceSet (u c : W ⟶ X) [IsAlgClosed k] [hX : IsSeparatedFunctor X]
    (h_red : ∀ x : W.obj (CommAlgCat.of k k[ε]), ConstIfCoincident u c x)
    {ι : Sort*} [Finite ι] (a : ι → EtaleChart d W)
    (h_cover : ∀ K : CommAlg k, IsField K → ∀ x : W.obj K, c.app K x = u.app K x →
      ∃ i : ι, x ∈ (a i).locus.obj K) :
    ∃ s : Finset (W.obj (CommAlgCat.of k k)), IsCoincidenceSet u c s := by
  -- In each chart the coincidences are cut out by an ideal `J i`. Choose a rational point on each
  -- of its finitely many components; as the coincidences have no nonzero tangent vectors
  -- (`h_red`), a component is that point.
  have h_ideal (i : ι) : ∃ J : Ideal (a i).coordRing, ∀ (B : CommAlg k) (φ : (a i).coordRing ⟶ B),
      c.app B (W.map φ (a i).point) = u.app B (W.map φ (a i).point) ↔ J ≤ RingHom.ker φ.hom := by
    simpa [← naturality_apply] using
      hX.exists_ideal (a i).coordRing (c.app (a i).coordRing (a i).point)
        (u.app (a i).coordRing (a i).point)
  choose J hJ using h_ideal
  have h_point ⦃i : ι⦄ ⦃p : Ideal (a i).coordRing⦄ (hp : p ∈ (J i).minimalPrimes) :
      ∃ o : (a i).coordRing →ₐ[k] k, p ≤ RingHom.ker o :=
        nullstellensatz_exists_le_ker hp.isPrime.ne_top
  choose o ho using h_point
  have h_fin (i : ι) : (J i).minimalPrimes.Finite :=
    have : IsNoetherianRing (a i).coordRing := FiniteType.isNoetherianRing k (a i).coordRing
    finite_minimalPrimes_of_isNoetherianRing (a i).coordRing (J i)
  -- `s` is the finite set of these points, over all charts and all minimal primes.
  let s : Finset (W.obj (CommAlgCat.of k k)) := (finite_iUnion fun i ↦
    (h_fin i).dependent_image fun p hp ↦ W.map (ofHom (o hp)) (a i).point).toFinset
  have h_mem (w : W.obj (CommAlgCat.of k k)) : w ∈ s ↔ ∃ (i : ι) (p : Ideal (a i).coordRing)
      (hp : p ∈ (J i).minimalPrimes), W.map (ofHom (o hp)) (a i).point = w := by
    simp [s]
  refine ⟨s, h_red, ?_, ?_⟩
  · -- The point `o hp` kills `J i`, so it is a coincidence.
    intro w hw
    obtain ⟨i, p, hp, rfl⟩ := (h_mem w).mp hw
    exact (hJ i (CommAlgCat.of k k) (ofHom (o hp))).mpr (hp.le.trans (ho hp))
  · -- A coincidence `x` with values in a field comes from a map `φ` out of the ring of a chart.
    intro K hK x hx
    obtain ⟨i, ⟨φ : (a i).coordRing ⟶ K⟩, (rfl : W.map φ (a i).point = x)⟩ := h_cover K hK x hx
    -- The kernel of `φ` is a prime containing `J i`, so it contains a minimal prime `p` of `J i`.
    have : IsDomain K := hK.isDomain
    have : (RingHom.ker φ.hom).IsPrime := RingHom.ker_isPrime φ.hom
    obtain ⟨p, hp, hp_ker⟩ := exists_minimalPrimes_le ((hJ i K φ).mp hx)
    -- A tangent vector at the point `o hp` that kills `J i` is a coincidence, hence constant: its
    -- `ε`-coordinates vanish.
    have h_tangent : ∀ v : (a i).coordRing →ₐ[k] k[ε], (∀ r : (a i).coordRing, (v r).fst = o hp r) →
        J i ≤ RingHom.ker v → ∀ r : (a i).coordRing, (v r).snd = 0 := by
      rintro v - hv_ker r
      have h_const : ofHom v = ofHom v ≫ SqZeroExt.fst ≫ structureMap :=
        (a i).eq_comp_of_map_point_eq _ (h_red _ ((hJ i _ (ofHom v)).mpr hv_ker))
      have h_const_r : v r = algebraMap k k[ε] (v r).fst := ConcreteCategory.congr_hom h_const r
      rw [h_const_r, algebraMap_eq_inl', snd_inl]
    -- So by Nakayama some `b` with `o hp b ≠ 0` multiplies the ideal of that point into `J i`.
    obtain ⟨b, hb, hb_ne⟩ : ∃ b ∈ (J i).colon (RingHom.ker (o hp)), o hp b ≠ 0 :=
      exists_mem_colon_of_tangent (k := k) rfl (hp.le.trans (ho hp)) h_tangent
    -- Since `b ∉ p`, that ideal lies in `p`, so `φ` factors through the point.
    have h_ker : RingHom.ker (o hp) ≤ p := fun r hr ↦
      (hp.isPrime.mem_or_mem (hp.le (Submodule.mem_colon.mp hb r hr))).resolve_left
        fun hb_mem ↦ hb_ne (RingHom.mem_ker.mp (ho hp hb_mem))
    obtain rfl : φ = ofHom (o hp) ≫ structureMap :=
      eq_comp_structureMap_of_ker_le (h_ker.trans hp_ker)
    exact ⟨_, (h_mem _).mpr ⟨i, p, hp, rfl⟩, W.map_comp_apply (ofHom (o hp)) structureMap _⟩

/-- Let `v` be a jet of `X` with values in `k ⊕ T*`, where `T` has dimension `d`, whose base point
lies in a chart `A` with `d` coordinates, and whose tangent vectors in distinct directions are
distinct. Then every tangent vector at the base point is one of these, and the coordinates of the
tangent vector in the direction `φ` are `D φ` for a linear isomorphism `D : T ≃ kᵈ`. Here `X` is
a functor on `E`-algebras, read on `k`-algebras through `restrictAlg E k`. -/
lemma EtaleChart.tangent_mem_range_of_jet {X : CommAlg E ⥤ Type 1} (A : EtaleChart d X)
    {T : FGModuleCat k} (hT : finrank k T = d)
    (v : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (hv : (restrictAlg E k ⋙ X).map SqZeroExt.fst v ∈
      A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)))
    (h_inj : Function.Injective (jetTangent v)) :
    (∀ w : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k k[ε]),
      (restrictAlg E k ⋙ X).map SqZeroExt.fst w = (restrictAlg E k ⋙ X).map SqZeroExt.fst v →
        w ∈ range (jetTangent v)) ∧
    ∃ D : T ≃ₗ[k] (Fin d → k), ∀ (φ : T) (α :
      A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
      X.map α A.point = jetTangent v φ → (fun i : Fin d ↦ (α (A.coordinate i)).snd) = D φ := by
  -- By definition, `IsSquareZero` of the projection `k ⊕ M → k` is the statement of
  -- `fst_surjective_and_kerIdeal_sq_eq_bot`.
  have h_sq {M : Type} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
      IsSquareZero ((restrictAlg E k).map (fst (M := M))) :=
    fst_surjective_and_kerIdeal_sq_eq_bot (k := k) (M := M)
  -- The chart is open and contains the base point of `v`, so it contains `v`: `v` is given by a
  -- map `γ` from the ring of the chart.
  obtain ⟨⟨γ : A.coordRing ⟶ (restrictAlg E k).obj (.of k (TrivSqZeroExt k (Dual k T)))⟩,
    (rfl : X.map γ A.point = v)⟩ := A.isOpenSubfunctor.mem_of_isSquareZero _ h_sq v hv
  -- The coordinates being étale, a tangent vector is determined by its base point and its
  -- coordinates.
  have h_uniq {α β : A.coordRing ⟶ (restrictAlg E k).obj (.of k k[ε])}
      (h_base : α ≫ (restrictAlg E k).map fst = β ≫ (restrictAlg E k).map fst)
      (h_coord : (fun i : Fin d ↦ (α (A.coordinate i)).snd) =
        fun i : Fin d ↦ (β (A.coordinate i)).snd) :
      α = β := by
    exact A.lift_unique h_sq h_base fun i ↦
      TrivSqZeroExt.ext (ConcreteCategory.congr_hom h_base (A.coordinate i)) (congrFun h_coord i)
  -- The tangent vector of `v` in the direction `φ` is given by the map `g φ`; all of them have the
  -- base point of `v`.
  let g (φ : T) : A.coordRing ⟶ (restrictAlg E k).obj (.of k k[ε]) :=
    γ ≫ (restrictAlg E k).map (ofHom (map (Dual.eval k T φ)))
  have h_jet_eq (φ : T) :
      jetTangent (W := restrictAlg E k ⋙ X) (X.map γ A.point) φ = X.map (g φ) A.point :=
    (X.map_comp_apply γ _ _).symm
  have hg_base (φ : T) : g φ ≫ (restrictAlg E k).map fst = γ ≫ (restrictAlg E k).map fst := by
    have h_fst_map : ofHom (map (Dual.eval k T φ)) ≫ SqZeroExt.fst = SqZeroExt.fst := by
      ext r
      simp [SqZeroExt.fst]
    simp only [g, Category.assoc, ← Functor.map_comp, h_fst_map]
  -- The coordinates of the tangent vector in the direction `φ` are linear in `φ` and
  -- injective, hence bijective by dimension.
  let L : T →ₗ[k] Fin d → k := .pi fun i ↦ (γ (A.coordinate i)).snd
  have hL_coord (φ : T) : (fun i : Fin d ↦ (g φ (A.coordinate i)).snd) = L φ := by
    ext i
    show (TrivSqZeroExt.map (Dual.eval k T φ) (γ (A.coordinate i))).snd = (γ (A.coordinate i)).snd φ
    exact snd_map (Dual.eval k T φ) _
  have hL : Function.Injective L := by
    intro φ ψ h_eq
    have hg : g φ = g ψ := h_uniq ((hg_base φ).trans (hg_base ψ).symm)
      (by rw [hL_coord, hL_coord, h_eq])
    apply h_inj
    rw [h_jet_eq φ, h_jet_eq ψ, hg]
  let D : T ≃ₗ[k] (Fin d → k) :=
    L.linearEquivOfInjective hL (hT.trans (Module.finrank_fin_fun k).symm)
  refine ⟨fun w hw ↦ ?_, D, fun φ α hα ↦ ?_⟩
  · -- A tangent vector `w` at the base point is given by a map `α`; it is `g φ` for the `φ` with
    -- the coordinates of `α`.
    obtain ⟨⟨α : A.coordRing ⟶ (restrictAlg E k).obj (.of k k[ε])⟩, (rfl : X.map α A.point = w)⟩ :=
      A.isOpenSubfunctor.mem_of_isSquareZero _ h_sq w (mem_of_eq_of_mem hw hv)
    obtain ⟨φ, hφ⟩ := D.surjective fun i : Fin d ↦ (α (A.coordinate i)).snd
    have h_base_eq : α ≫ (restrictAlg E k).map fst = γ ≫ (restrictAlg E k).map fst := by
      apply A.injective
      show X.map (α ≫ (restrictAlg E k).map fst) A.point =
        X.map (γ ≫ (restrictAlg E k).map fst) A.point
      rw [X.map_comp_apply, X.map_comp_apply]
      exact hw
    obtain rfl : g φ = α := h_uniq ((hg_base φ).trans h_base_eq.symm) ((hL_coord φ).trans hφ)
    exact ⟨φ, h_jet_eq φ⟩
  · obtain rfl : α = g φ := A.injective _ (hα.trans (h_jet_eq φ))
    exact hL_coord φ

/-- Let `v` be a jet of `X` with values in `k ⊕ T*`, where `T` has dimension `d`, whose base point
lies in a chart `A` and whose tangent vectors in distinct directions are distinct. Then every
`k[ε]`-point `w` of `X` with the base point of `v` is a tangent vector `jetTangent v φ` of `v`. -/
lemma EtaleChart.mem_range_jetTangent_of_injective {X : CommAlg E ⥤ Type 1} (A : EtaleChart d X)
    {T : FGModuleCat k} (hT : finrank k T = d)
    (v : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (hv : (restrictAlg E k ⋙ X).map SqZeroExt.fst v ∈
      A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)))
    (h_inj : Function.Injective (jetTangent v))
    (w : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k k[ε]))
    (hw : (restrictAlg E k ⋙ X).map SqZeroExt.fst w = (restrictAlg E k ⋙ X).map SqZeroExt.fst v) :
    w ∈ range (jetTangent v) := by
  exact (A.tangent_mem_range_of_jet hT v hv h_inj).left w hw

/-- Let `v` be a jet of `X` with values in `k ⊕ T*`, where `T` has dimension `d`, whose base point
lies in a chart `A` and whose tangent vectors in distinct directions are distinct. Then there is a
linear isomorphism `D : T ≃ kᵈ` such that every `α` representing `jetTangent v φ` in the chart has
`ε`-parts of its coordinates equal to `D φ`. -/
lemma EtaleChart.exists_linearEquiv_coordinate_jetTangent {X : CommAlg E ⥤ Type 1}
    (A : EtaleChart d X) {T : FGModuleCat k} (hT : finrank k T = d)
    (v : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (hv : (restrictAlg E k ⋙ X).map SqZeroExt.fst v ∈
      A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)))
    (h_inj : Function.Injective (jetTangent v)) :
    ∃ D : T ≃ₗ[k] (Fin d → k), ∀ (φ : T) (α :
      A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
      X.map α A.point = jetTangent v φ → (fun i : Fin d ↦ (α (A.coordinate i)).snd) = D φ := by
  exact (A.tangent_mem_range_of_jet hT v hv h_inj).right

/-- Let every field-valued point of `W` lie in a chart with `d` coordinates. Let `P` be a tangent
polynomial of `c`, `u` at `w`, that is `P t = P 0 * det (1 - t (dc)⁻¹ du)`, with `P 1 ≠ 0`. Then for
every `t : k`, `HasJacobianRatio u c d t (P t / P 1) w` holds: in every chart of `X` containing
`c w` there is a matrix `N` of determinant `P t / P 1` with `t du v - dc v = N (du v - dc v)` for
all tangent vectors `v` at `w`. -/
lemma IsTangentPoly.hasJacobianRatio_eval_div {X : CommAlg E ⥤ Type 1}
    {c u : W ⟶ restrictAlg E k ⋙ X} {w : W.obj (CommAlgCat.of k k)} {P : Polynomial k}
    (hP : IsTangentPoly d c u w P) (hW : IsChartCovered d W) (hP_one : P.eval 1 ≠ 0) (t : k) :
    HasJacobianRatio u c d t (P.eval t / P.eval 1) w := by
  -- The tangent vectors at `w` are the `jetTangent v φ`, `φ ∈ T`, with `dc` injective and
  -- `du = dc ∘ B`. As `P 1 ≠ 0`, `S = 1 - B` is invertible, and
  -- `t du - dc = (1 - t B) S⁻¹ (du - dc)` when `dc` identifies `T` with the coordinates of a chart.
  obtain ⟨T, v, B, hT, rfl, hc_inj, hu, hP_eval⟩ := hP
  have hB_det : (1 - B).det ≠ 0 := fun h_zero ↦
    hP_one (by rw [hP_eval 1, one_smul, h_zero, mul_zero])
  obtain ⟨S, rfl⟩ : ∃ S : T ≃ₗ[k] T, 1 - S.toLinearMap = B :=
    ⟨(1 - B).equivOfDetNeZero hB_det, by simp⟩
  have hu_sub (φ : T) : u.app _ (jetTangent v φ) = c.app _ (jetTangent v (φ - S φ)) := hu φ
  have h_tangent : ∀ x : W.obj (CommAlgCat.of k k[ε]), W.map fst x = W.map fst v →
      x ∈ range (jetTangent v) := by
    obtain ⟨A, hA⟩ := hW.exists_chart _ (Field.toIsField k) (W.map fst v)
    exact EtaleChart.mem_range_jetTangent_of_injective (E := k) A hT v hA hc_inj.of_comp
  -- In a chart `A` around `c w` the tangent vector `c (jetTangent v φ)` has coordinates `D φ`.
  intro A hw ξ
  have hc_nat (φ : T) : jetTangent (c.app _ v) φ = c.app _ (jetTangent v φ) :=
    (naturality_apply c _ v).symm
  have hv_chart : (restrictAlg E k ⋙ X).map fst (c.app _ v) ∈ A.locus.obj _ :=
    mem_of_eq_of_mem (naturality_apply c _ v).symm hw
  have hcv_inj : Function.Injective (jetTangent (c.app _ v)) := fun φ ψ h_eq ↦
    hc_inj (((hc_nat φ).symm.trans h_eq).trans (hc_nat ψ))
  obtain ⟨D, hD⟩ : ∃ D : T ≃ₗ[k] (Fin d → k), ∀ (φ : T)
      (α : A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
      X.map α A.point = jetTangent (c.app _ v) φ → ξ α = D φ :=
    A.exists_linearEquiv_coordinate_jetTangent hT (c.app _ v) hv_chart hcv_inj
  let N : Module.End k T := (1 - t • (1 - S.toLinearMap)) ∘ₗ S.symm.toLinearMap
  refine ⟨(D.toLinearMap ∘ₗ N ∘ₗ D.symm.toLinearMap).toMatrix', ?_, fun x α γ hx hα hγ ↦ ?_⟩
  · -- The determinant is `det (1 - t B) / det S = P t / P 1`.
    have hP_one_eq : P.eval 1 = P.eval 0 * S.toLinearMap.det := by
      rw [hP_eval 1, one_smul, sub_sub_cancel]
    have hP_zero : P.eval 0 ≠ 0 := left_ne_zero_of_mul (hP_one_eq.symm.trans_ne hP_one)
    have hN_det : N.det = (1 - t • (1 - S.toLinearMap)).det / S.toLinearMap.det := by
      rw [LinearMap.det_comp, S.det_coe_symm, div_eq_mul_inv]
    rw [LinearMap.det_toMatrix', LinearMap.det_conj, hN_det, hP_eval t, hP_one_eq,
      mul_div_mul_left _ _ hP_zero]
  · -- For `x = jetTangent v φ` the coordinates of `u x` and `c x` are `D (φ - S φ)` and `D φ`.
    obtain ⟨φ, rfl⟩ := h_tangent x hx
    have hγ_coord : ξ γ = D φ := hD φ γ (hγ.trans (hc_nat φ).symm)
    have hα_coord : ξ α = D (φ - S φ) := hD _ α (hα.trans ((hu_sub φ).trans (hc_nat _).symm))
    have h_N : N (-S φ) = t • (φ - S φ) - φ := by
      simp only [N, LinearMap.comp_apply, LinearEquiv.coe_coe, map_neg,
        LinearEquiv.symm_apply_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply]
      module
    calc
      t • ξ α - ξ γ = D (t • (φ - S φ) - φ) := by
        rw [hα_coord, hγ_coord, map_sub D (t • (φ - S φ)) φ, map_smul]
      _ = D (N (-S φ)) := by rw [h_N]
      _ = (D.toLinearMap ∘ₗ N ∘ₗ D.symm.toLinearMap).toMatrix' *ᵥ (ξ α - ξ γ) := by
        rw [LinearMap.toMatrix'_mulVec, hα_coord, hγ_coord, ← map_sub, sub_sub_cancel_left]
        simp

/-- Let every field-valued point of `W` lie in a chart with `d` étale coordinates. Let `P` be a
tangent polynomial of `c`, `u` at the `k`-point `w`, that is, the algebraic form of
`P t = P 0 * det (1 - t (dc)⁻¹ du)` on the tangent space at `w`, and suppose `P 1 ≠ 0`. Then every
`k[ε]`-valued point `x` of `W` above `w` that is a coincidence of `u` and `c` is constant. -/
lemma IsTangentPoly.constIfCoincident {c u : W ⟶ X} {w : W.obj (CommAlgCat.of k k)}
    {P : Polynomial k} (hP : IsTangentPoly d c u w P) (hW : IsChartCovered d W)
    (hP_one : P.eval 1 ≠ 0) {x : W.obj (CommAlgCat.of k k[ε])} (hx : W.map SqZeroExt.fst x = w) :
    ConstIfCoincident u c x := by
  -- The tangent vectors at `w` are the `jetTangent v φ`, `φ ∈ T`, with `dc` injective and
  -- `du = dc ∘ B`. As `P 1 ≠ 0`, the map `1 - B` is injective.
  obtain ⟨T, v, B, hT, rfl, hc_inj, hu, hP_eval⟩ := hP
  have hB_det : (1 - B).det ≠ 0 := fun h_zero ↦
    hP_one (by rw [hP_eval 1, one_smul, h_zero, mul_zero])
  have hB_inj : Function.Injective (1 - B : Module.End k T) :=
    ((1 - B).equivOfDetNeZero hB_det).injective
  obtain ⟨A, hA⟩ := hW.exists_chart _ (Field.toIsField k) (W.map fst v)
  obtain ⟨φ, rfl⟩ := EtaleChart.mem_range_jetTangent_of_injective (E := k) A hT v hA hc_inj.of_comp
    x hx
  -- A coincidence `jetTangent v φ` has `φ = B φ` by injectivity of `dc`, so `φ = 0`.
  intro (h_coin : c.app _ (jetTangent v φ) = u.app _ (jetTangent v φ))
  have h_fixed : φ = B φ := hc_inj (h_coin.trans (hu φ))
  have h_ker : (1 - B) φ = (1 - B) 0 := by simpa [sub_eq_zero] using h_fixed
  obtain rfl : φ = 0 := hB_inj h_ker
  -- `jetTangent v 0` is constant: both sides are images of `v` under the same map
  -- `k ⊕ T* → k → k[ε]`.
  have h_map : ofHom (TrivSqZeroExt.map (Dual.eval k T 0)) =
      ofHom (TrivSqZeroExt.map (Dual.eval k T 0)) ≫ SqZeroExt.fst ≫ structureMap := by
    ext r <;> simp
  show W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T 0))) v =
    W.map (SqZeroExt.fst ≫ structureMap) (W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T 0))) v)
  rw [← W.map_comp_apply, ← h_map]

end IsolatedCoincidences

/-!
## Local terms of the diagonal class at simple coincidences

The pull-back of the diagonal class along the twisted graph `scaledGraph t u c` is a sum of point
classes over the coincidences of `u` and `c`. Near one coincidence the computation is the
transformation law `New.Variety.symbolClass_transformation` for Grothendieck symbols.
-/

section FixedPointFormula

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.TrivSqZeroExt _root_.CommAlgCat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.HodgeTest _root_.Field

variable {k : Type} [Field k] [CharZero k] {d : ℕ} {W X : CommAlg k ⥤ Type 1}

omit [CharZero k] in
/-- The universal symbol `symbolClass` in degree `d` is compatible with a change of the base
field: for a field `E` of characteristic `0` over `k`, the base change to `E` of the symbol over
`k` is the symbol over `E`. -/
lemma symbolClass_baseChange {E : Type} [Field E] [CharZero E] [Algebra k E] :
    (symbolClass (k := k) (d := d)).baseChange (k := E) = symbolClass := by
  -- Both classes are given by the same determinant cocycle on the same relation; the three
  -- compatibilities hold by unfolding the identity maps.
  refine witnessed.pull_cocycleClass exists_jouanolouRel_of_unimodular
    exists_jouanolouRel_of_unimodular _ (𝟙 _) { app _ := ↾Prod.snd } ?_ ?_ ?_
  · -- the relation over `E` maps into the relation over `k`
    tauto
  · -- the two determinant cocycles agree
    tauto
  · -- the map of relative chains is the identity
    tauto

omit [CharZero k] in
/-- Let `U` be an open subfunctor of `X × X` and `x` a point of `W` with values in a square-zero
extension `A ⊕ M`. If `(u x, c x)` lies in `U`, then so does `scaledGraph t u c x`: the two pairs
agree modulo `M`, and membership in an open subfunctor is decided modulo a square-zero ideal. -/
lemma preimage_lift_le_preimage_scaledGraph (t : k) (u c : W ⟶ X) {U : Subfunctor (X ⊗ X)}
    (hU : IsOpenSubfunctor U) :
    (U.preimage (CartesianMonoidalCategory.lift u c)).whisker HodgeTest.sqZeroExt ≤
      (U.whisker HodgeTest.sqZeroExt).preimage (scaledGraph t u c) := by
  intro C x hx
  -- Modulo `M` the pairs `scaledGraph t u c x` and `(u x, c x)` agree, and the latter lies in `U`.
  have base_eq : (X ⊗ X).map C.baseProj ((scaledGraph t u c).app C x) =
      (X ⊗ X).map C.baseProj ((CartesianMonoidalCategory.lift u c).app (sqZeroExt.obj C) x) := by
    refine Prod.ext ?_ rfl
    show X.map C.baseProj (u.app _ (W.map ((scaleModule t sqZeroExt).app C) x)) = _
    rw [u.naturality_apply]
    exact (X.map_comp_apply ((scaleModule t sqZeroExt).app C) C.baseProj _).symm
  refine hU.mem_of_isSquareZero C.baseProj fst_surjective_and_kerIdeal_sq_eq_bot _ ?_
  exact (congrArg (fun p ↦ p ∈ U.obj C.baseAlg) base_eq).mpr (U.map C.baseProj hx)

omit [CharZero k] in
/-- Let `s` be the set of coincidences of `u` and `c` (`IsCoincidenceSet`), `a` a chart of `W`
with ring `a.coordRing`, and `ζ : a.coordRing ⟶ k` a `k`-point of `a` that lies in `s` and is the
only point of `s` in `a`. Let `I` be an ideal of `a.coordRing` that cuts out the coincidences in
`a`: a map `α` from `a.coordRing` kills `I` exactly when the point `α` of `W` is a coincidence. Then
`I` contains the ideal `ker ζ` of the point `ζ`. -/
lemma ker_le_of_cuts_out_coincidences {u c : W ⟶ X} {s : Finset (W.obj (of k k))}
    (hs : IsCoincidenceSet u c s) (a : EtaleChart d W) (ζ : a.coordRing ⟶ of k k)
    (hw : W.map ζ a.point ∈ s)
    (ha_off : a.point ∈ (offPoints (s \ {W.map ζ a.point} : Set (W.obj (of k k)))).obj a.coordRing)
    {I : Ideal a.coordRing}
    (h_cut : ∀ {C : CommAlg k} (α : a.coordRing ⟶ C),
      I ≤ ker α.hom ↔ c.app C (W.map α a.point) = u.app C (W.map α a.point)) :
    ker ζ.hom ≤ I := by
  obtain ⟨h_red, h_coin, h_field⟩ := hs
  -- Nakayama: a tangent vector that kills `I` is a coincidence, hence constant, so `I` generates
  -- `ker ζ` near `ζ`.
  have h_tangent : ∀ p : a.coordRing →ₐ[k] DualNumber k, (∀ r : a.coordRing, (p r).fst = ζ r) →
      I ≤ ker p → ∀ r : a.coordRing, (p r).snd = 0 := by
    rintro p - hp r
    have h_const : ofHom p = ofHom p ≫ SqZeroExt.fst ≫ structureMap :=
      a.eq_comp_of_map_point_eq _ (h_red _ ((h_cut (ofHom p)).mp hp))
    have h_const_r : p r = algebraMap k (DualNumber k) (p r).fst :=
      ConcreteCategory.congr_hom h_const r
    rw [h_const_r, algebraMap_eq_inl', snd_inl]
  obtain ⟨b, hb_colon, hb_ne⟩ : ∃ b ∈ I.colon (ker ζ.hom), ζ b ≠ 0 :=
    exists_mem_colon_of_tangent (k := k) rfl ((h_cut ζ).mpr (h_coin _ hw)) h_tangent
  -- A field point `κ` that kills the colon ideal is a coincidence in the chart `a`, so it comes
  -- from `ζ`, against `ζ b ≠ 0`. Hence the colon ideal is `⊤`.
  have colon_top : (I.colon (ker ζ.hom)).map (𝟙 a.coordRing :).hom = ⊤ := by
    refine (map_eq_top_iff_forall_isField _ (𝟙 _)).mpr fun K κ hK h_le ↦ ?_
    obtain ⟨z, hz, hκz⟩ : ∃ z ∈ s, W.map (𝟙 a.coordRing ≫ κ) a.point = W.map structureMap z :=
      h_field K hK _ ((h_cut _).mp (le_colon.trans h_le))
    refine ha_off K κ hK ⟨z, ⟨hz, fun hzw ↦ hb_ne ?_⟩, hκz⟩
    have hκ : 𝟙 a.coordRing ≫ κ = ζ ≫ structureMap :=
      a.eq_comp_of_map_point_eq _ (by rw [hκz, Set.mem_singleton_iff.mp hzw])
    simpa [hκ, hK.nontrivial] using h_le hb_colon
  exact (Submodule.colon_eq_top_iff_subset _).mp (by simpa using colon_top)

omit [CharZero k] in
/-- Off the coincidences, the twisted graph avoids the diagonal. Let every field-valued coincidence
of `u` and `c` come from a point of the finite set `s`. Then `scaledGraph t u c` maps the
square-zero points of the complement `offPoints s` of `s` into the complement `offDiagonal X` of
the diagonal. -/
lemma offPoints_whisker_le_preimage_scaledGraph [IsSeparatedFunctor X] {E : Type} [Field E]
    [CharZero E] [Algebra k E] {W : CommAlg E ⥤ Type 1} (u c : W ⟶ restrictAlg k E ⋙ X)
    (s : Finset (W.obj (of E E))) (t : E)
    (h_field : ∀ K : CommAlg E, IsField K → ∀ x : W.obj K, c.app K x = u.app K x →
      ∃ w ∈ s, x = W.map structureMap w) :
    (offPoints (s : Set (W.obj (of E E)))).whisker sqZeroExt ≤
      (((offDiagonal X).whisker (restrictAlg k E)).whisker sqZeroExt).preimage
        (scaledGraph t u c) := by
  have off_open : IsOpenSubfunctor ((offDiagonal X).whisker (restrictAlg k E)) :=
    (isOpenSubfunctor_offDiagonal (X := X)).whisker_restrictAlg
  intro C x hx
  -- It is enough that `(u x, c x)` avoids the diagonal, and this is checked at field-valued
  -- points, where a point of the diagonal is a coincidence and so comes from `s`.
  refine preimage_lift_le_preimage_scaledGraph t u c off_open C ?_
  refine (off_open.preimage _).fieldLocus_le _ fun K α hK ↦ ?_
  exact mem_offDiagonal_of_ne (X := X) hK fun h_eq ↦ hx K α hK (h_field K hK _ h_eq.symm)

/-- The multiplicity at one coincidence. On `O`, the class `δ` (relative to the complement of the
diagonal) is the symbol of the coordinate differences of the chart `A`; `lift u c` maps the chart
`a` of `W`, with a point `ζ`, into `O`; `φ`, `ψ` write `u`, `c` on `a`; their difference `f` cuts
out `w = W.map ζ a.point` and generates `ker ζ`; `m` is the Jacobian ratio at `w`. Then on `a`,
relative to the complement of `w`, `δ.baseChange` (`δ` read on `E`-algebras through
`restrictAlg k E`) pulls back along `scaledGraph t u c` to `m • [df / f]`. -/
lemma map_pointMap_map_scaledGraph_eq_smul_symbolClass [IsSeparatedFunctor X] {E : Type}
    [Field E] [CharZero E] [Algebra k E] {W : CommAlg E ⥤ Type 1} {u c : W ⟶ restrictAlg k E ⋙ X}
    {s : Finset (W.obj (of E E))} {t m : E} {δ : HodgeH (relFreeAb (offDiagonal X)) d}
    {A : EtaleChart d X} {O : Subfunctor (X ⊗ X)} (hO : IsOpenSubfunctor O)
    (h_near : IsDiagonalSymbolOn δ A O)
    (off_le : (offPoints (s : Set (W.obj (of E E)))).whisker sqZeroExt ≤
      (((offDiagonal X).whisker (restrictAlg k E)).whisker sqZeroExt).preimage (scaledGraph t u c))
    {a : EtaleChart d W} {ζ : a.coordRing ⟶ of E E}
    (ha_O : a.point ∈
      ((O.whisker (restrictAlg k E)).preimage (CartesianMonoidalCategory.lift u c)).obj a.coordRing)
    {φ ψ : A.coordRing ⟶ (restrictAlg k E).obj a.coordRing}
    (hφ : X.map φ A.point = u.app a.coordRing a.point)
    (hψ : X.map ψ A.point = c.app a.coordRing a.point) {f : Fin d → a.coordRing}
    (hf : f = (φ ∘ A.coordinate : Fin d → a.coordRing) - (ψ ∘ A.coordinate : Fin d → a.coordRing))
    (ker_le : ker ζ.hom ≤ span (.range f))
    (f_cut : CutsOutLocus W (ComesFromPoints {W.map ζ a.point}) a.point f)
    (V_le : (offPoints {W.map ζ a.point}).preimage (pointMap a.point) ≤
      (offPoints (s : Set (W.obj (of E E)))).preimage (pointMap a.point))
    (hJ : HasJacobianRatio u c d t m (W.map ζ a.point))
    (hc_mem_O : (c.app (of E E) (W.map ζ a.point), c.app (of E E) (W.map ζ a.point)) ∈
      O.obj ((restrictAlg k E).obj (of E E))) :
    HodgeH.map (relFreeAb.map (pointMap a.point) V_le)
        (H.map hodgeCoeff ((relFreeAb.map (scaledGraph t u c) off_le :) :
          sqZeroExt ⋙ relFreeAb (offPoints (s : Set (W.obj (of E E)))) ⟶
            sqZeroExt ⋙ restrictAlg k E ⋙ relFreeAb (offDiagonal X)) d δ.baseChange) =
      m • HodgeH.map (relFreeAb.map (U := unimodular) (pointMap (A := a.coordRing) ⟨f⟩)
        f_cut.preimage_fieldLocus_not.le) symbolClass := by
  let r : CommAlg E ⥤ CommAlg k := restrictAlg k E
  let q : sqZeroExt ⋙ relFreeAb (offPoints (s : Set (W.obj (of E E)))) ⟶
      sqZeroExt ⋙ r ⋙ relFreeAb (offDiagonal X) := (relFreeAb.map (scaledGraph t u c) off_le :)
  let V := (offPoints {W.map ζ a.point}).preimage (pointMap a.point)
  obtain ⟨Q, hQ_det, hQ_tan⟩ := hJ A (h_near.fst_mem_locus hc_mem_O)
  -- The two classes on the chart are compared at its universal point
  -- `ν : a.coordRing → a.coordRing ⊕ a.coordRing ^ d`: pull-back along `e` is injective on
  -- cohomology.
  obtain ⟨ν, ν_fst, hν⟩ := a.exists_section_isCohomEquiv
  obtain ⟨h_unit, h_eqv⟩ := hν f_cut.preimage_fieldLocus_not
  refine (h_eqv d).injective ?_
  let P : HodgeTest E := ⟨a.coordRing, Fin d⟩
  let e : relFreeAb (someUnitLocus (c := P) f) ⟶ sqZeroExt ⋙ relFreeAb V :=
    (relFreeAb.map (𝟙 _) h_unit ≫
      relFreeAb.map (U := V.whisker sqZeroExt) (pointMap ⟨ν⟩) le_rfl :)
  let ρ := relFreeAb.map (U := offPoints s) (pointMap a.point) V_le
  let τ := relFreeAb.map (U := unimodular) (pointMap (A := a.coordRing) ⟨f⟩)
    f_cut.preimage_fieldLocus_not.le
  -- At the image `y` of the universal point, `δ` is the symbol of `F`, which lifts `f`.
  let S : CommAlg k := r.obj (sqZeroExt.obj P)
  let y : (X ⊗ X).obj S := (scaledGraph t u c).app P (W.map ν a.point)
  let φ' : A.coordRing ⟶ S := (φ ≫ r.map ν) ≫ r.map ((scaleModule t sqZeroExt).app P)
  let ψ' : A.coordRing ⟶ S := ψ ≫ r.map ν
  let F : Fin d → S := fun i ↦ φ' (A.coordinate i) - ψ' (A.coordinate i)
  have hy_O : y ∈ O.obj S :=
    preimage_lift_le_preimage_scaledGraph t u c hO.whisker_restrictAlg _ (Subfunctor.map _ ν ha_O)
  obtain ⟨F_cut, h_refl, δ_eq⟩ : IsLocalSymbol δ y (fun _ x ↦ x.1 = x.2) F 1 :=
    h_near.isLocalSymbol hy_O
      (map_comp_map_point_eq_app_map_of_map_point_eq
        (map_comp_map_point_eq_app_map_of_map_point_eq hφ _) _)
      (map_comp_map_point_eq_app_map_of_map_point_eq hψ _)
  have F_fst (i : Fin d) : TrivSqZeroExt.fst (F i) = f i := by
    rw [hf]
    exact congrArg₂ Sub.sub (ν_fst (φ (A.coordinate i))) (ν_fst (ψ (A.coordinate i)))
  let V' := (offDiagonal X).preimage (pointMap y)
  have unit_le : someUnitLocus (c := P) f ≤
      ((V'.whisker r).whisker sqZeroExt).preimage (pointMap (A := P) ⟨𝟙 S⟩) := by
    intro C σ ⟨i, hi⟩
    rw [← F_fst i] at hi
    exact F_cut.preimage_fieldLocus_not.ge _
      (projSpace.span_eq_top_of_isUnit i (isUnit_iff_isUnit_fst.2 hi))
  let β : relFreeAb (someUnitLocus (c := P) f) ⟶ sqZeroExt ⋙ r ⋙ relFreeAb V' :=
    (relFreeAb.map _ unit_le :)
  let γ := relFreeAb.map (U := offDiagonal X) (pointMap y) h_refl
  let γ' := relFreeAb.map (U := unimodular) (pointMap (A := S) ⟨F⟩)
    F_cut.preimage_fieldLocus_not.le
  have h_square : (e ≫ sqZeroExt.whiskerLeft ρ) ≫ q =
      β ≫ sqZeroExt.whiskerLeft (r.whiskerLeft γ) := by
    refine relFreeAb.hom_ext fun C σ ↦ congrArg (relFreeAb.mk _) ?_
    exact (congrArg _ (W.map_comp_apply ν (sqZeroExt.map σ.down) a.point)).trans
      ((scaledGraph t u c).naturality_apply σ.down (W.map ν a.point))
  have δ_bc : HodgeH.map (r.whiskerLeft γ) δ.baseChange =
      HodgeH.map (r.whiskerLeft γ') symbolClass :=
    calc _ = HodgeH.baseChange (k := E) (δ.map γ) := (HodgeH.baseChange_map ..).symm
      _ = HodgeH.baseChange (symbolClass.map γ') := congrArg _ (δ_eq.trans (one_smul ..))
      _ = _ := (HodgeH.baseChange_map ..).trans (congrArg _ symbolClass_baseChange)
  -- The transformation law: `F = (f, t du - dc)`, `ν ∘ f = (f, du - dc)`, and modulo `f` the
  -- second components are related by `Q`, whose determinant is `m`.
  have h_symbol : H.map _ (β ≫ sqZeroExt.whiskerLeft (r.whiskerLeft γ')) d symbolClass =
      m • H.map _ (e ≫ sqZeroExt.whiskerLeft τ) d symbolClass := by
    refine symbolClass_transformation (f := F) (g := fun l ↦ ν (f l)) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (funext F_fst) 1 (Q.map (algebraMap ..)) _ ?_ (fun i j ↦ ker_le ?_) ?_
    · rw [Matrix.one_mulVec]
      exact funext fun l ↦ (ν_fst (f l)).symm
    · change ζ (t • (ν _).snd j - (ν _).snd j - _) = 0
      exact apply_tangent_sub_sum_eq_zero hφ hψ hf ν ν_fst hQ_tan i j
    · simp [← hQ_det, map_det]
  calc H.map _ e d (HodgeH.map ρ (H.map _ q d δ.baseChange))
    _ = H.map _ ((e ≫ sqZeroExt.whiskerLeft ρ) ≫ q) d δ.baseChange :=
      (map_comp ..).symm.trans (map_comp ..).symm
    _ = H.map _ (β ≫ sqZeroExt.whiskerLeft (r.whiskerLeft γ)) d δ.baseChange := by rw [h_square]
    _ = H.map _ (β ≫ sqZeroExt.whiskerLeft (r.whiskerLeft γ')) d symbolClass :=
      (map_comp ..).trans ((congrArg _ δ_bc).trans (map_comp ..).symm)
    _ = m • H.map _ (e ≫ sqZeroExt.whiskerLeft τ) d symbolClass := h_symbol
    _ = H.map _ e d (m • HodgeH.map τ symbolClass) :=
      (congrArg _ (map_comp ..)).trans (map_push ..).symm

/-- The local terms of the diagonal class. If `X` has an atlas of dimension `d`, some `δ` in
`Hdg^d(X × X)` works for every field `E` of characteristic `0` over `k`, every separated `W` over
`E` with field points in charts of dimension `d`, every `t : E` and all `u c : W ⟶ X` with reduced
coincidences `s` and `n w = det((t du − dc)(du − dc)⁻¹)` at `w ∈ s`. (a) Some class relative to
`offPoints s` (points avoiding `s`) is `n w • [dg/g]` near each `w`, where the functions `g` cut out
`w`. (b) `δ.baseChange`, the class `δ` over `k` read on `E`-algebras through `restrictAlg k E`,
pulls back to `∑ n w • pointClass d w` along `scaledGraph t u c`, the map `w ↦ (u (s_t w), c w)` on
square-zero extensions, where `s_t(a, m) = (a, t m)`. -/
lemma exists_diagonal_local_terms (hX : HasAtlas d X) :
    ∃ δ : HodgeH (freeAb.obj (X ⊗ X)) d,
      ∀ {E : Type} [Field E] [CharZero E] [Algebra k E] {W : CommAlg E ⥤ Type 1}
        [IsSeparatedFunctor W] [IsChartCovered d W] (u c : W ⟶ restrictAlg k E ⋙ X)
        (s : Finset (W.obj (of E E))) (t : E) (n : W.obj (of E E) → E),
        IsCoincidenceSet u c s → (∀ w ∈ s, HasJacobianRatio u c d t (n w) w) →
          -- (a)
          (∃ ξ : HodgeH (relFreeAb (offPoints s)) d, IsPointSum s n ξ) ∧
          -- (b)
          H.map hodgeCoeff (freeAb.map (scaledGraph t u c)) d δ.baseChange =
            ∑ w ∈ s, n w • pointClass d w := by
  -- Take the class `δ` of the diagonal with supports (`exists_diagonal_class`) and forget the
  -- supports. Its pull-back along `scaledGraph t u c` has supports in `s`, so it is enough to find
  -- its multiplicity at each `w ∈ s` (`IsPointSum.map_eq_sum_pointClass`). Near `w` the differences
  -- `f` of the coordinates of `u` and `c` cut out `w`, and the transformation law
  -- `symbolClass_transformation` gives the multiplicity `n w`.
  obtain ⟨δ, hδ⟩ := exists_diagonal_class hX
  refine ⟨.map (relFreeAb.π _) δ, ?_⟩
  intro E hE_field hE_char hE_alg W hW_sep hW_cov u c s t n hs hJ
  obtain ⟨h_red, h_coin, h_field⟩ := hs
  let r : CommAlg E ⥤ CommAlg k := restrictAlg k E
  -- Off `s` there is no coincidence, so `scaledGraph t u c` maps into the complement of the
  -- diagonal.
  have off_le : (offPoints s).whisker sqZeroExt ≤
      (((offDiagonal X).whisker r).whisker sqZeroExt).preimage (scaledGraph t u c) :=
    offPoints_whisker_le_preimage_scaledGraph u c s t h_field
  let q : sqZeroExt ⋙ relFreeAb (offPoints (X := W) s) ⟶
      sqZeroExt ⋙ r ⋙ relFreeAb (offDiagonal X) := (relFreeAb.map (scaledGraph t u c) off_le :)
  suffices h_loc : IsPointSum s n (U := offPoints s) (H.map _ q d δ.baseChange) by
    refine ⟨⟨_, h_loc⟩, ?_⟩
    rw [← h_loc.map_eq_sum_pointClass rfl]
    -- Forgetting supports commutes with base change and with the pull-back.
    have forget_bc : (HodgeH.map (relFreeAb.π (offDiagonal X)) δ).baseChange (k := E) =
        HodgeH.map (r.whiskerLeft (relFreeAb.π (offDiagonal X))) δ.baseChange :=
      HodgeH.baseChange_map ..
    have forget_pull : H.map _ (freeAb.map (scaledGraph t u c)) d
        (HodgeH.map (r.whiskerLeft (relFreeAb.π (offDiagonal X))) δ.baseChange) =
        H.map _ (sqZeroExt.whiskerLeft (relFreeAb.π (offPoints (X := W) s)) ≫ q) d
          δ.baseChange :=
      (map_comp ..).symm
    exact (congrArg _ forget_bc).trans (forget_pull.trans (map_comp ..))
  intro w hw
  -- A chart `A` of `X` and an open `O ∋ (c w, c w)`: by `h_near` every point of `O` comes from `A`,
  -- the differences of its coordinates cut out the diagonal, and `δ` is their symbol.
  obtain ⟨A, O, hO, hc_mem_O, h_near⟩ := hδ _ (c.app _ w) (toIsField E)
  -- A chart `a` of `W` at `w = ζ a.point` that `lift u c` maps into `O` and that avoids `s \ {w}`.
  have h_open : IsOpenSubfunctor ((O.whisker r).preimage (lift u c :) ⊓ offPoints
    (s \ {w} : Set _)) :=
    (hO.whisker_restrictAlg.preimage (lift u c :)).inf isOpenSubfunctor_offPoints
  have hw_O : (u.app (of E E) w, c.app (of E E) w) ∈ O.obj (r.obj (of E E)) := by
    rwa [← h_coin w hw]
  have hw_off : w ∈ (offPoints (X := W) (s \ {w} : Set _)).obj (of E E) := by
    simp [mem_offPoints_iff, toIsField, ComesFromPoints]
  obtain ⟨a, ⟨⟨ζ : a.coordRing ⟶ of E E⟩, rfl⟩, ha_O, ha_off⟩ :=
    h_open.exists_mem_locus_and_point_mem (toIsField E) ⟨hw_O, hw_off⟩
  -- `φ`, `ψ` express `u`, `c` in the charts; the differences `f` cut out the coincidences.
  obtain ⟨⟨φ : A.coordRing ⟶ r.obj a.coordRing⟩, hφ⟩ := h_near.fst_mem_locus ha_O
  obtain ⟨⟨ψ : A.coordRing ⟶ r.obj a.coordRing⟩, hψ⟩ := h_near.snd_mem_locus ha_O
  obtain ⟨h_cut, -⟩ := h_near.isLocalSymbol ha_O hφ hψ
  let f : Fin d → a.coordRing := (φ ∘ A.coordinate : _ → a.coordRing) -
    (ψ ∘ A.coordinate : _ → a.coordRing)
  replace h_cut {C : CommAlg E} (α : a.coordRing ⟶ C) :
      span (.range f) ≤ ker α.hom ↔ c.app C (W.map α a.point) = u.app C (W.map α a.point) := by
    rw [c.naturality_apply, u.naturality_apply, eq_comm]
    exact h_cut _ (r.map α)
  -- The coincidences are reduced and `w` is the only one in `a`, so `f` generates `ker ζ`.
  have ker_le : ker ζ.hom ≤ span (.range f) :=
    ker_le_of_cuts_out_coincidences ⟨h_red, h_coin, h_field⟩ a ζ hw ha_off h_cut
  -- So `f` cuts out exactly the point `w` of the chart `a`.
  have f_cut : CutsOutLocus W (ComesFromPoints {W.map ζ a.point}) a.point f := by
    refine fun C α ↦ ⟨fun hα ↦ ?_, fun ⟨_, rfl, hα⟩ ↦ (h_cut α).mpr ?_⟩
    · simp [ComesFromPoints, eq_comp_structureMap_of_ker_le (ker_le.trans hα)]
    · rw [hα, c.naturality_apply, u.naturality_apply]
      exact congrArg _ (h_coin _ hw)
  have V_le : (offPoints {W.map ζ a.point}).preimage (pointMap a.point) ≤
      (offPoints s).preimage (pointMap a.point) := by
    -- A point that avoids `w` avoids `s`, as the chart `a` avoids `s \ {w}`.
    intro C p hp K κ hK ⟨z, hz, hκz⟩
    exact (offPoints _).map p.down ha_off K κ hK
      ⟨z, ⟨hz, fun hzw ↦ hp K κ hK ⟨z, hzw, hκz⟩⟩, hκz⟩
  -- On the chart `a`, the class is `n w` times the symbol of `f`.
  exact ⟨a, f, ⟨_, rfl⟩, f_cut, V_le,
    map_pointMap_map_scaledGraph_eq_smul_symbolClass hO h_near off_le ha_O hφ hψ rfl ker_le f_cut
      V_le (hJ _ hw) hc_mem_O⟩

end FixedPointFormula

end New.Variety

/-!
## The product of a point class with a point class of a curve

`New.Variety.IsPointSum.cup_pointClass`: in Hodge cohomology (`New.Variety.HodgeH`) the external
product (`New.Variety.cup`) of the classes `New.Variety.pointClass` of a point of `X` and a point of
a curve `Y` is the class of the product point. On a product chart this is
`New.Variety.symbolClass_succ`, the product rule for the symbols `[dT / T]`; excision carries it to
`X × Y`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.GenericFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCategory _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring R[1/p] of a p-adic test and the square-zero extension W(R♭)[1/p]/(ker θ)²

Let `c` be a p-adic test with ring R = `c.ProdRing`, a product of valuation rings over O_C. Put K =
R[1/p] (`New.Variety.PadicTest.GenericRing`) and B = W(R♭)[1/p]/(ker θ)², where θ is Fontaine's map.
Since p is not a zero divisor in R, the map R → K is injective. B is a square-zero extension of K by
K, and the map ℚ̄_p → K lifts uniquely to B over ℤ_p. Both constructions are functorial in `c`.

## Main definitions and results

* `New.Variety.genericOver`, `New.Variety.thickeningOver`: `c ↦ K` and `c ↦ B` as functors to
  `k`-algebras.
* `New.Variety.thickeningOver.exact_mulMu_proj`: `0 → K → B → K → 0` is exact; the first map comes
  from multiplication by `μ` (`New.Period.mu`).
* `New.Variety.exists_periodAlg_iso_genericAlg`, `New.Variety.hasZariskiDescent_genericOver`: `K` as
  a completed tensor product; Zariski descent.

Notions from other files:
* `New.Variety.PadicTest.TiltRing`: The tilt R♭, the inverse limit of R/p along Frobenius.
* `New.Period.Ainf`: The ring A_inf of p-typical Witt vectors over the tilt O♭ of O_C.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

noncomputable section

/-! ## The ring R[1/p] and injectivity of R → R[1/p] -/

/-! ## The square-zero extension W(R♭)[1/p]/(ker θ)² of R[1/p] -/

section GenericFibreTests

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.GRHReadable.New.Period _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.IsLocalization _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.New.Variety.PadicTest _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.Quot _root_.Algebra.FormallySmooth _root_.RingHom.FormallySmooth _root_.Algebra.FormallyUnramified _root_.RingHom.FormallyUnramified

section

variable {p : ℕ} [ThePrime p] (c : PadicTest)

/-! ### Comparison with completed tensor products, and Zariski descent -/

/-- On p-adic tests with ring R there is a natural isomorphism of ℂ_p-modules (bound as `θ` in the
statement) from ℂ_p ⊗_{O_C} (O_C ⊗_{A_inf} W(R^♭))^, the hat denoting p-adic completion, to R[1/p],
sending a ⊗ (1 ⊗ w) to a · (Fontaine's map `fontaineTheta` applied to w). -/
lemma exists_periodAlg_iso_genericAlg :
    ∃ θ : asModules (tilt ⋙ periodAlg OC) ⋙ tensorWith ℂ_[p] ℂ_[p] ≅ asModules genericAlg,
      ∀ (c : PadicTest) (a : ℂ_[p]) (w : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)),
        θ.hom c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w)) =
          c.genericStructureMap a * algebraMap c.ProdRing c.GenericRing
            (fontaineTheta c.ProdRing p w) := by
  -- Compose three isomorphisms: `thetaIso : O_C ⊗ W(ProdRing♭) ≅ ProdRing` under completion, the
  -- inverse of `ProdRing ≅ ProdRing^`, and `ℂ_p ⊗ ProdRing ≅ ProdRing[1/p]`.
  let toCpl : algFunctor ≅ algFunctor ⋙ algCompletion OC p :=
    isoOfAppBijective (algFunctor.whiskerLeft (algCompletion.of OC p)) fun c ↦
      AdicCompletion.of_bijective_iff.mpr c.isAdicComplete_prodRing
  let θ : tilt ⋙ periodAlg OC ≅ algFunctor :=
    isoWhiskerRight thetaIso (algCompletion OC p) ≪≫ toCpl.symm
  have hθ (c : PadicTest) (w : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)) :
      θ.hom c (.of _ _ (1 ⊗ₜ w)) = fontaineTheta c.ProdRing p w := by
    rw [← c.thetaIso_hom_one_tmul w]
    exact (congrArg _ (adicMap_algebraMap ..)).trans (toCpl.hom_inv_id_app_apply ..)
  let invert : asModules algFunctor ⋙ tensorWith ℂ_[p] ℂ_[p] ≅ asModules genericAlg :=
    NatIso.ofComponents
      (fun c ↦
        ((isLocalization_iff_isPushout _ ℂ_[p]).1
          (c.isLocalization_genericRing _)).symm.out.equiv.toModuleIso)
      fun f ↦ ModuleCat.hom_ext <| tmul_ext fun a x ↦ by
        -- `erw` rewrites through the composite module maps and the pushout equivalence.
        erw [map_smul (mapGeneric f), mapGeneric_algebraMap]
        rfl
  refine ⟨isoWhiskerRight θ (asModules (𝟭 _) ⋙ tensorWith ℂ_[p] ℂ_[p]) ≪≫ invert, fun c a w ↦ ?_⟩
  -- `invert` sends `a ⊗ x` to `a • x`, and `θ` sends `1 ⊗ w` to `θ(w)`.
  exact (congrArg (a • algebraMap c.ProdRing c.GenericRing ·) (hθ c w)).trans
    (c.algebraGenericRing.smul_def' a _)

end

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

namespace thickeningOver

/-! ### The square-zero extension `0 → c.GenericRing → c.Thickening → c.GenericRing → 0` -/

/-- The additive map R[1/p] → W(R^♭)[1/p]/(ker θ)² sending θ(x) to the class of μx, where
μ = [ε] − 1. It is well defined since θ is onto and μ · ker θ ⊆ (ker θ)². -/
def mulMu : genericOver c →+ thickeningOver c :=
  c.thickeningProj.toAddMonoidHom.liftOfSurjective
    c.thickeningProj_surjective_and_ker_thetaGeneric.1
    ⟨AddMonoidHom.mulLeft ⟦algebraMap Ainf _ mu⟧, fun b hb ↦ by
      -- `μ` and `b` both lie in the kernel of `thickeningProj`, whose square is zero.
      exact (sq _).ge.trans_eq c.ker_thickeningProj_sq (mul_mem_mul c.thetaGeneric_mu hb)⟩

/-- `mulMu` sends `θ(b)` to `μ b`. -/
lemma mulMu_thickeningProj (b : c.Thickening) :
    mulMu c (c.thickeningProj b) = (algebraMap Ainf c.Thickening mu * b : c.Thickening) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- `proj` kills the image of `mulMu`, since `θ(μ) = 0`. -/
lemma proj_mulMu : ∀ t : genericOver.obj c, proj c (mulMu c t) = 0 := by
  refine c.thickeningProj_surjective_and_ker_thetaGeneric.left.forall.mpr fun b ↦ ?_
  -- `proj c` is `thickeningProj`, and `θ(μ) = 0`.
  change c.thickeningProj (mulMu c (c.thickeningProj b)) = 0
  rw [mulMu_thickeningProj, map_mul,
    show c.thickeningProj (algebraMap Ainf c.Thickening mu) = 0 from c.thetaGeneric_mu, zero_mul]

/-- `mulMu` is linear over the thickening, which acts on `R[1/p]` through `proj`. -/
lemma mulMu_proj_mul (b : thickeningOver.obj c) :
    ∀ t : genericOver.obj c, mulMu c (proj c b * t) = b * mulMu c t := by
  refine c.thickeningProj_surjective_and_ker_thetaGeneric.left.forall.mpr fun b' ↦ ?_
  -- `erw`: `b` lives in `thickeningOver.obj c`, and `proj c b` is `c.thickeningProj b` only up to
  -- unfolding.
  erw [← map_mul, mulMu_thickeningProj, mulMu_thickeningProj, mul_left_comm]
  rfl

/-- `mulMu` commutes with the maps induced by a morphism `f` of tests. -/
lemma map_mulMu (d : PadicTest) (f : c ⟶ d) :
    ∀ t : genericOver.obj c, thickeningOver.map f (mulMu c t) = mulMu d (genericOver.map f t) := by
  refine c.thickeningProj_surjective_and_ker_thetaGeneric.left.forall.mpr fun b ↦ ?_
  change mapThickening f (mulMu c (c.thickeningProj b)) =
    mulMu d (mapGeneric f (c.thickeningProj b))
  rw [← thickeningProj_mapThickening, mulMu_thickeningProj, mulMu_thickeningProj,
    map_mul (mapThickening f), AlgHom.commutes]

end thickeningOver

end New.Variety

end GenericFibreTests

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.Map
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleCarrierBaseAlgCarrierObjHodgeTestAddCommGrpCatHodgeCoeff _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Variety.HodgeTatePair end GRHReadable.New.Variety.HodgeTatePair
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.thickeningOver end GRHReadable.New.Variety.thickeningOver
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

section HodgeTatePairs

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.New.Variety.HodgeTest _root_.TrivSqZeroExt _root_.ExteriorAlgebra _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.thickeningOver _root_.CommAlgCat _root_.CliffordAlgebra

set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

/-! ### The category of pairs -/

variable (X : HodgeTatePair)

namespace HodgeTatePair

/-- The functor (S,M) ↦ (T,M) to the tests of Hodge cohomology, sending (f,φ) to the ring map
induced by f and the second component of φ. -/
def toHodgeTest : HodgeTatePair ⥤ HodgeTest k := by
  refine ⟨(⟨·.GenericRing, _⟩), (⟨_, .snd .. ∘ₛₗ ·.2⟩), ?_, ?_⟩
  all_goals
    intros
    apply HodgeTest.hom_ext <;> aesop

/-! ### The rings `B_{S,M}` -/

/-- Let `f : X ⟶ Y` be a morphism of pairs and `x = (b, (s, m))` a point of `B_S ×_T (T ⊕ M)`, so
that `b` projects to `s` in `T`. Then the image of `b` under the map of tests `testMap f`
projects to the image of `s` in `T'`. -/
lemma proj_map_fst {X Y : HodgeTatePair} (f : X ⟶ Y) (x : X.PairRing) :
    thickeningOver.proj Y.test (thickeningOver.map (testMap f) (PairRing.base x)) =
      genericOver.map (testMap f) (PairRing.sqZero x).fst :=
  (thickeningOver.proj.naturality_apply (testMap f) (PairRing.base x)).trans (congrArg _ x.property)

seal PadicTest.genericAlg in
/-- Let `f : X ⟶ Y` be a morphism of pairs with `moduleMap f = (φ₀, φ₁)`. The map from
`B_S ×_T (T ⊕ M)` to `B_{S'}` sending `x = (b, (s, m))` to `f₀(b) + μ·φ₀(m)` is multiplicative,
where `f₀ = testMap f` and `μ·_` is `thickeningOver.mulMu`, induced by multiplication by
`μ = [ε] − 1`. -/
lemma map_base_add_mulMu_mul {X Y : HodgeTatePair} (f : X ⟶ Y) (x y : X.PairRing) :
    thickeningOver.map (testMap f) (PairRing.base (x * y)) +
        thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero (x * y)).snd).fst =
      (thickeningOver.map (testMap f) (PairRing.base x) +
          thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero x).snd).fst) *
        (thickeningOver.map (testMap f) (PairRing.base y) +
          thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero y).snd).fst) := by
  -- Write x = (b, (s, m)) and y = (b', (s', m')). As b projects to s and b' to s', the term
  -- μ·φ₀(s m' + s' m) is f₀(b) · μ·φ₀(m') + f₀(b') · μ·φ₀(m); the product of two μ-terms vanishes.
  have h_cross : mulMu Y.test (moduleMap f (PairRing.sqZero (x * y)).snd).fst =
      thickeningOver.map (testMap f) (PairRing.base x) *
          mulMu Y.test (moduleMap f (PairRing.sqZero y).snd).fst +
        thickeningOver.map (testMap f) (PairRing.base y) *
          mulMu Y.test (moduleMap f (PairRing.sqZero x).snd).fst := by
    rw [← mulMu_proj_mul, ← mulMu_proj_mul, proj_map_fst, proj_map_fst]
    simp [PairRing.sqZero]
  have h_mulMu_mul_mulMu (u v : genericOver.obj Y.test) : mulMu Y.test u * mulMu Y.test v = 0 := by
    rw [← mulMu_proj_mul, proj_mulMu, zero_mul, map_zero]
  rw [h_cross, PairRing.base, MulMemClass.coe_mul, Prod.fst_mul, map_mul, add_mul, mul_add, mul_add,
    h_mulMu_mul_mulMu]
  ring

seal PadicTest.genericAlg in
/-- Let `f : X ⟶ Y` be a morphism of pairs with `moduleMap f = (φ₀, φ₁)`. The map from
`B_S ×_T (T ⊕ M)` to `B_{S'}` sending `x = (b, (s, m))` to `f₀(b) + μ·φ₀(m)`, `f₀ = testMap f`, is
additive; `map_base_add_mulMu_mul` says that it is multiplicative. -/
lemma map_fst_add_mulMu_add {X Y : HodgeTatePair} (f : X ⟶ Y) (x y : X.PairRing) :
    thickeningOver.map (testMap f) (PairRing.base (x + y)) +
        thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero (x + y)).snd).fst =
      (thickeningOver.map (testMap f) (PairRing.base x) +
          thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero x).snd).fst) +
        (thickeningOver.map (testMap f) (PairRing.base y) +
          thickeningOver.mulMu Y.test (moduleMap f (PairRing.sqZero y).snd).fst) := by
  have h_base : PairRing.base (x + y) = PairRing.base x + PairRing.base y := rfl
  have h_snd : (PairRing.sqZero (x + y)).snd =
      (PairRing.sqZero x).snd + (PairRing.sqZero y).snd := rfl
  rw [h_base, h_snd, map_add, map_add, Prod.fst_add, map_add, add_add_add_comm]

seal PadicTest.genericAlg in
/-- The functor (S, M) ↦ B_{S,M} = B_S ×_T (T ⊕ M) to k-algebras. A morphism (f, (φ₀, φ₁)) acts by
(b, (s, m)) ↦ (f(b) + μ·φ₀(m), (f(s), φ₁(m))), where μ·_ is `thickeningOver.mulMu`; the first
component is additive and multiplicative by `map_fst_add_mulMu_add` and `map_base_add_mulMu_mul`. -/
def pairAlg : HodgeTatePair ⥤ CommAlg k where
  obj X := CommAlgCat.of k X.PairRing
  map {X Y} f := CommAlgCat.ofHom <| AlgHom.codRestrict
    (AlgHom.prod
      { toFun (x : X.PairRing) :=
          thickeningOver.map f.1 x.1.1 + thickeningOver.mulMu Y.test (f.2 x.1.2.snd).fst
        map_one' := by simp
        map_mul' := map_base_add_mulMu_mul f
        map_zero' := by simp
        map_add' := map_fst_add_mulMu_add f
        commutes' r := by simp [algebraMap_eq_inl'] }
      (((toHodgeTest ⋙ HodgeTest.sqZeroExt).map f).1.comp (AlgHom.pullbackSnd ..)))
    Y.PairRing
    fun x ↦ (map_add ..).trans ((add_eq_left.2 (proj_mulMu ..)).trans (proj_map_fst f x))
  map_id X := by ext : 4 <;> simp <;> rfl
  map_comp f g := by
    ext : 4
    · -- in the first component, `thickeningOver.mulMu` is additive and natural
      change _ = thickeningOver.map _ (_ + _) + _
      simp [← map_mulMu, add_assoc]
      rfl
    · simp
      rfl

/-- The natural projection of k-algebras B_S ×_T (T ⊕ M) → T ⊕ M. -/
def toSqZero : pairAlg ⟶ toHodgeTest ⋙ HodgeTest.sqZeroExt where
  app _ := CommAlgCat.ofHom (AlgHom.pullbackSnd ..)

/-! ### Coefficients, the contraction cocycle and its powers -/

/-- The functor sending a pair (S,M) to the abelian group ⋀_T M, the restriction of the
coefficients of Hodge cohomology. -/
abbrev formCoeff : HodgeTatePair ⥤ AddCommGrpCat := toHodgeTest ⋙ hodgeCoeff

seal PadicTest.genericAlg in
/-- The cocycle from Λ = ⋀_T M (`formCoeff`) to itself that assigns to a morphism (f, φ) with
φ = (φ₀, φ₁) the map `New.Variety.contraction φ` : ⋀M → ⋀M', which contracts with φ₀ and applies
φ₁ to the remaining factors. -/
def contractionCocycle : Cocycle formCoeff formCoeff where
  component f := uliftFunctor.map (AddCommGrpCat.ofHom (contraction f.2).toAddMonoidHom)
  cocycle_comp f g := by
    -- The cocycle identity is the chain rule for contractions. It is proved by induction on the
    -- form, together with the functoriality of `exteriorMapSnd`.
    have h_chain x :
        contraction (f ≫ g).2 x =
          exteriorMapSnd g.2 (contraction f.2 x) + contraction g.2 (exteriorMapSnd f.2 x) ∧
        exteriorMapSnd (f ≫ g).2 x = exteriorMapSnd g.2 (exteriorMapSnd f.2 x) := by
      induction x using left_induction <;> simp_all [Algebra.algebraMap_eq_smul_one,
        mul_add] <;> module
    exact ext fun x ↦ congrArg ULift.up (h_chain x.1).1

/-- For h : ℕ, the class in total Ext(Λ, F) given by the h-th Yoneda power of the class of
`contractionCocycle` in Ext¹(Λ, Λ), followed by the projection of ⋀M onto its degree-zero part T.
Here Λ = `formCoeff`, (S, M) ↦ ⋀_T M, and F = `scalarCoeff`, (S, M) ↦ T. -/
def contractionPow : ℕ → TotalH formCoeff scalarCoeff
  -- In degree zero: the projection of the exterior algebra onto its scalar part.
  | 0 => TotalH.homClass
      { app X := uliftFunctor.map <| AddCommGrpCat.ofHom
          (@algebraMapInv (toHodgeTest.obj X).baseAlg _
            ((toHodgeTest.obj X).Index → X.GenericRing) ..).toAddMonoidHom
        naturality _ _ f := AddCommGrpCat.ext fun x ↦
          congrArg ULift.up (algebraMapInv_exteriorMap (toHodgeTest.map f).2 x.down) }
  | h + 1 => TotalH.comp contractionCocycle.cohomClass (contractionPow h)

seal PadicTest.genericAlg in
/-- The class `contractionPow h` is `k`-linear. For `t : k`, multiplication by `t` on `Λ = ⋀ M`
(`CoeffAction.act t` on `hodgeCoeff`), followed by `contractionPow h`, is `t • contractionPow h`,
where `k` acts on `F = T` by the `CoeffAction` instance on `scalarCoeff`. -/
lemma act_comp_contractionPow (t : k) (h : ℕ) :
    comp (TotalH.homClass (toHodgeTest.whiskerLeft (End.asHom (CoeffAction.act t))))
      (contractionPow h) =
      t • contractionPow h := by
  induction h with
  | zero =>
    -- `contractionPow 0` is the class of `algebraMapInv`, the degree-zero component, which is
    -- `k`-linear
    simp only [smul_eq_comp, contractionPow, ← homClass_comp]
    congr 1 with c
    exact congrArg ULift.up (algebraMapInv (R := c.GenericRing).map_smul_of_tower t _)
  | succ h ih =>
    -- the cocycle `contractionCocycle` commutes with multiplication by `t`, since contraction is
    -- semilinear
    set m : formCoeff ⟶ formCoeff := toHodgeTest.whiskerLeft (CoeffAction.act t).asHom
    have h_smul {c d : HodgeTatePair} (f : c ⟶ d) (z : ExteriorAlgebra c.GenericRing _) :
        contraction f.snd (t • z) = t • contraction f.snd z := by
      simpa using (contraction f.snd).map_smulₛₗ (t • 1) z
    have h_comm : comp contractionCocycle.cohomClass (.homClass m) =
        comp (.homClass m) contractionCocycle.cohomClass :=
      contractionCocycle.cohomClass_naturality contractionCocycle m m
        fun _ _ f ↦ ext fun x ↦ congrArg ULift.up (h_smul f x.down)
    rw [contractionPow, ← TotalH.comp_assoc_of_sq h_comm, ih, comp_smul]

end HodgeTatePair

end HodgeTatePairs

/-! ## The Hodge–Tate maps λ_h: naturality, scaling and the product rule -/

section HodgeTateMap

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.HodgeTatePair _root_.GRHReadable.Finset _root_.Finset _root_.ExteriorAlgebra

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {N N' : AbFunctor (CommAlg k)}

/-- For a functor `N` from `k`-algebras to abelian groups, the total cohomology on pairs `(S, M)`
of `(S, M) ↦ N(B_{S,M})` with coefficients `scalarCoeff`, `(S, M) ↦ T = S[1/p]`; the target of
`λ_h`. -/
abbrev PairH (N : CommAlg k ⥤ AddCommGrpCat) : Type 2 := TotalH (pairAlg ⋙ N) scalarCoeff

/-- The Hodge–Tate map `λ_h` on the degree-`q` Hodge cohomology of `N`. A class `x` is pulled back
along `B_{S,M} → T ⊕ M` to the cohomology on pairs, put in total degree `q`, and composed with
`contractionPow h`: the `h`-th power of the class of the contraction cocycle, followed by the
projection of `⋀ M` to degree zero. -/
def hodgeTateMap {q : ℕ} (h : ℕ) : HodgeH N q →ₗ[k] PairH N where
  toFun x := comp ((Comparison.restrict toHodgeTest hodgeCoeff).pull
    (Functor.whiskerRight toSqZero N) q x).toTotalH (contractionPow h)
  map_add' := by simp
  -- the scalar acts through the coefficients, and `act_comp_contractionPow` moves it past
  -- `contractionPow h`
  map_smul' := by
    simp [← comp_smul, ← act_comp_contractionPow, comp_assoc_of_eq, of_comp_homClass,
      Comparison.pull, H.map, H.push, Functor.mapExtAddHom, H.smul_eq_push,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- For `α : N' ⟶ N`, the `k`-linear pull-back from `PairH N` to `PairH N'` along the natural map
`N'(B_{S,M}) → N(B_{S,M})` induced by `α`. -/
def PairH.map (α : N' ⟶ N) : PairH N →ₗ[k] PairH N' where
  toAddHom := (pullbackAlong (pairAlg.whiskerLeft α)).toAddHom
  map_smul' := comp_smul

set_option backward.isDefEq.respectTransparency false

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
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.LinearIndependence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The chart `c` with coordinates `w`, embedded in a field by `κ`, is a generic point of the
component of the `k`-point `z` (coordinates `v`), with a Noether normalisation `Λ` of `κ ∘ w`. -/
structure New.Variety.IsGenericChart {k : Type} [Field k] {R : CommRingCat} [Algebra R k]
    {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    (z : PointsIn Y (of k k)) (c : EtaleChart d (algPointsOf k R Y)) {F : Type} [Field F]
    [Algebra k F] (κ : c.coordRing ⟶ of k F) (w : ι → c.coordRing) {n : ℕ}
    (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1) (v : ι → k) : Prop where
  /-- `κ` is injective. -/
  injective : Function.Injective κ
  /-- `w` are homogeneous coordinates of the point of the chart, with a unit entry. -/
  isCoordsWithUnit_point : IsCoordsWithUnit L c.point w
  /-- The form `Λ 0` takes the value `1` at `w`. -/
  evalForms_zero : evalForms Λ w 0 = 1
  /-- `Λ` is a Noether normalisation of the image of `w` in the field. -/
  isNoetherNormalization : IsNoetherNormalization Λ (κ ∘ w)
  /-- `v` are homogeneous coordinates of `z`, with a unit entry. -/
  isCoordsWithUnit_z : IsCoordsWithUnit L z v
  /-- `z` lies on the cone of the generic point. -/
  isHomogeneousSolution : IsHomogeneousSolution k (κ ∘ w) v

/-- Let `k` be a field of characteristic zero and an `R`-algebra, and let `Y` be a scheme over
`Spec R` with an atlas of dimension `d` on its points (`HasAtlas`), projectively embedded by the
line bundle `L` with sections indexed by the finite type `ι` (`IsProjEmbedding`, which includes
that `Y → Spec R` is proper). For every `k`-point `z` of `Y` there are an étale chart `c`, a field
extension `F` of `k` with a map `κ : c.coordRing ⟶ F`, coordinates `w : ι → c.coordRing`, linear
forms `Λ 0`, …, `Λ n` over `k` in the variables `ι` and coordinates `v : ι → k` of `z` with
`IsGenericChart L z c κ w Λ v`: the map `κ` is a generic point of a component of `Y` containing
`z`, and `Λ` is a Noether normalisation of `κ ∘ w`. -/
lemma New.Variety.exists_generic_chart {k : Type} [Field k] [CharZero k] {R : CommRingCat}
    [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ}
    [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] (z : PointsIn Y (of k k)) :
    ∃ (c : EtaleChart d (algPointsOf k R Y)) (F : Type) (_ : Field F) (_ : Algebra k F)
      (κ : c.coordRing ⟶ of k F) (w : ι → c.coordRing) (n : ℕ)
        (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1)
      (v : ι → k), IsGenericChart L z c κ w Λ v := by
  obtain ⟨a, ζ, w₀, rfl, hw₀⟩ := exists_chart_coords (d := d) L z (toIsField _)
  -- `a.coordRing` is reduced and noetherian: a minimal prime `q` below `ζ` is the annihilator of
  -- some `γ`.
  have h_reduced : IsReduced a.coordRing := isReduced_of_etale a.etale
  have h_noetherian : IsNoetherianRing a.coordRing := FiniteType.isNoetherianRing k a.coordRing
  have h_ker_prime : (ker ζ.hom').IsPrime := ker_isPrime ζ.hom'
  obtain ⟨q, hq, hζ⟩ : ∃ q ∈ (colon (⊥ : Ideal a.coordRing) {1}).minimalPrimes, q ≤ ker ζ.hom' :=
    exists_minimalPrimes_le fun x hx ↦ by simp_all
  have h_q_prime : q.IsPrime := Ideal.IsMinimalPrime.isPrime hq
  obtain ⟨γ, hγ⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hq
  obtain ⟨ψ, hψ⟩ : ∃ ψ : a.coordRing →ₐ[k] q.ResidueField, q = ker ψ :=
    ⟨algHom .., q.ker_algebraMap_residueField.symm⟩
  have hψ_iff (x : a.coordRing) : ψ x = 0 ↔ x * γ = 0 := by simpa [hψ] using Ideal.ext_iff.mp hγ x
  rw [hψ] at hζ
  have ⟨_, i, hi⟩ := hw₀
  have h_ψw_ne : (fun i : ι ↦ ψ (w₀ i)) ≠ 0 := ne_iff.mpr ⟨i, (hi.map ψ).ne_zero⟩
  obtain ⟨n, Λ, hΛ_ne, hΛ⟩ := exists_isNoetherNormalization (k := k) h_ψw_ne
  -- Invert `β`, the product of `γ` and the value of `Λ 0`. Neither factor is in `q` (`γ * γ ≠ 0`),
  -- so `ψ` factors through a map `κ`, which is injective since inverting `γ` kills `q`.
  let β : a.coordRing := γ * evalForms Λ w₀ 0
  have hψγ : ψ γ ≠ 0 := by simpa [hψ_iff, ← sq] using hψ_iff 1
  have h_unit_β : IsUnit (ψ β) := by simp [β, comp_aeval_apply, hΛ_ne, hψγ]
  obtain ⟨κ, hκψ⟩ : ∃ κ : of k (Localization.Away β) ⟶ of k q.ResidueField,
      toAway β ≫ κ = ofHom ψ := (exists_toAway_comp_iff β (ofHom ψ)).mpr h_unit_β
  cases hκψ
  have h_unit_γ : IsUnit (algebraMap a.coordRing (Localization.Away β) γ) :=
    isUnit_of_dvd β ⟨_, rfl⟩
  have hκ : Function.Injective κ :=
    injective_of_map_algebraMap_zero (M := .powers β) _ κ.hom'.toRingHom fun r hr ↦
      h_unit_γ.mul_right_cancel (by rw [← map_mul, (hψ_iff r).mp hr, map_zero, zero_mul])
  -- The value of `Λ 0` is now a unit `u`; divide the coordinates by it.
  let u : (Localization.Away β)ˣ := (isUnit_of_dvd β (Dvd.intro_left γ rfl)).unit
  let w : ι → Localization.Away β := u⁻¹ • toAway β ∘ w₀
  have hw : IsCoordsWithUnit L (a.away β).point w := hw₀.map_unit_smul (toAway β) u⁻¹
  have hw₁ : evalForms Λ w 0 = 1 := by
    simp only [w, Units.smul_def]
    rw [evalForms_smul, evalForms_map]
    exact u.inv_mul
  -- In the residue field the old and the new coordinates differ by a unit `t`.
  obtain ⟨t, ht⟩ : ∃ t : (of k q.ResidueField)ˣ, t • κ ∘ w = κ ∘ toAway β ∘ w₀ :=
    (hw.comp κ).exists_unit_smul_eq ((hw₀.comp _).comp κ)
  have hΛw : IsNoetherNormalization Λ (κ ∘ w) := by
    rw [← inv_smul_smul t (κ ∘ w), ht]
    exact hΛ t⁻¹
  have h_cone : IsHomogeneousSolution k (κ ∘ w) (κ ∘ toAway β ∘ w₀) := by
    rw [← ht]
    exact IsHomogeneousSolution.smul (AlgHom.id k _) _ .refl
  exact ⟨a.away β, q.ResidueField, inferInstance, inferInstance, κ, w, n, Λ, ζ ∘ w₀, hκ, hw, hw₁,
    hΛw, hw₀.comp ζ, .of_ker _ _ hζ h_cone⟩

/-- If `Λ` is a Noether normalisation of the image of `w` in a field and `Λ 0` is `1` at `w`, then
the values of `Λ 1`, …, `Λ n` at `w` are algebraically independent. -/
lemma New.Variety.injective_aeval_of_isNoetherNormalization {k A F ι : Type} [Field k] [CommRing A]
    [Algebra k A] [Field F] [Algebra k F] (κ : A →ₐ[k] F) {w : ι → A} {n : ℕ}
    {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1} (hw₁ : evalForms Λ w 0 = 1)
    (hΛ : IsNoetherNormalization Λ (κ ∘ w)) :
    Function.Injective (aeval (R := k) (evalForms Λ w ∘ succ)) := by
  refine algebraicIndependent_iff.mpr fun P hP ↦ ?_
  obtain ⟨h_indep, -⟩ := hΛ
  -- Homogenise the relation `P` to a form `G`, which agrees with `P` wherever `X 0` is `1`.
  obtain ⟨G, hG, h_eval⟩ : ∃ G : MvPolynomial (Fin (n + 1)) k,
      G.IsHomogeneous (rename succ P).totalDegree ∧
      ∀ {B : Type} [CommRing B] [Algebra k B] (φ : MvPolynomial (Fin (n + 1)) k →ₐ[k] B),
        φ (X 0) = 1 → φ G = φ (rename succ P) :=
    exists_homogenization (isHomogeneous_X k 0) (P.rename succ) le_rfl
  have hGw : aeval (evalForms Λ (κ ∘ w)) G = 0 := by
    rw [evalForms_map, Function.comp_def, ← comp_aeval_apply]
    simp [aeval_rename, h_eval, hw₁, hP]
  -- By `hΛ` the form `G` is zero; setting `X 0 = 1` in it gives back `P`.
  simpa [h_eval, comp_def, bind₁_rename] using
    h_indep.map (aeval (cons (1 : MvPolynomial (Fin n) k) X)) hG hGw

/-- The fibre of a linear projection over a general point lies in a given open set. Let `L` embed
`Y` (over `Spec R`) in projective space, and let the field point `η` of `Y` have `L`-coordinates
`κ ∘ w`, where `κ` embeds `A` in a field. Let `Λ 0` be `1` at `w`, and let every non-zero element of
`A` be a root of a polynomial over `k[X₁, …, Xₙ]` (`Xᵢ` acting as `Λ i` at `w`) with non-zero
constant term. If an open `V` contains `η`, then for some `q`, every field point `x` of `Y` lies in
`V` when its `L`-coordinates `v` lie on the cone of `κ ∘ w` (homogeneous polynomials vanishing at
`κ ∘ w` vanish at `v`) and satisfy `Λ v = [1 : q]`. -/
lemma New.Variety.exists_fibre_mem_of_isOpenSubfunctor {k : Type} [Field k] [CharZero k]
    {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type}
    [Finite ι] {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {A : CommAlg k} {F : Type}
    [Field F] [Algebra k F] {κ : A ⟶ of k F} (hκ : Function.Injective κ) {w : ι → A} {n : ℕ}
    {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1} (hw₁ : evalForms Λ w 0 = 1)
    (h_root : ∀ r : A, r ≠ 0 → ∃ P : Polynomial (MvPolynomial (Fin n) k),
      P.coeff 0 ≠ 0 ∧ P.eval₂ (aeval (R := k) (evalForms Λ w ∘ succ)).toRingHom r = 0)
    {η : PointsIn Y (of k F)} (hη : IsCoordsWithUnit L η (κ ∘ w))
    {V : Subfunctor (algPointsOf k R Y)} (hV : IsOpenSubfunctor V) (hηV : η ∈ V.obj (of k F)) :
    ∃ q : Fin n → k, ∀ K : CommAlg k, IsField K → ∀ (x : PointsIn Y K) (v : ι → K),
      IsHomogeneousSolution k (κ ∘ w) v → evalForms Λ v = structureMap ∘ Fin.cons 1 q →
      IsCoordsWithUnit L x v → x ∈ V.obj K := by
  -- Where some polynomial `b` is a unit, the cone lies in `V`; take a relation `P` of `b(w)`.
  obtain ⟨b, hb, h_unit⟩ := hη.exists_mem_open_of_isUnit hV hηV
  have hbw : aeval w b ≠ 0 := by simpa [← hκ.ne_iff, comp_aeval_apply, comp_def] using hb
  obtain ⟨P, hP₀, hP⟩ := h_root (aeval w b) hbw
  obtain ⟨q, hq⟩ : ∃ q : Fin n → k, MvPolynomial.eval q (P.coeff 0) ≠ 0 := by
    contrapose! hP₀
    exact MvPolynomial.funext (by simpa using hP₀)
  refine ⟨q, fun K hK x v hv hΛv hx ↦ ?_⟩
  let h_field : Field K := hK.toField
  -- Homogenised by `Λ 0`, the relation `P(b)` gives a form `G` with its value wherever `Λ 0` is `1`
  -- (`h_eval`); `G` vanishes at `w`, hence at `v`. If `b` vanished at `v`, so would the constant
  -- term of `P` at `q`.
  obtain ⟨G, hG, h_eval⟩ :=
    exists_homogenization (Λ 0).prop (P.eval₂ (bind₁ (Λ ·.succ)).toRingHom b) le_rfl
  have hGw : aeval w G = 0 := by
    simpa [h_eval, hw₁, P.eval₂_eq_sum_range, aeval_bind₁ w, comp_def, evalForms] using hP
  have hGκw : aeval (κ ∘ w) G = 0 := (IsHomogeneousSolution.refl.map κ.hom') hG hGw
  have hbv : aeval v b ≠ 0 := by
    intro hbv
    have hGv : aeval v G = algebraMap k K (MvPolynomial.eval q (P.coeff 0)) := by
      simp [aeval_bind₁ v, h_eval, hbv, congrFun hΛv, ← comp_def, aeval_algebraMap_apply,
        P.eval₂_eq_sum_range, sum_range_succ']
    exact hq ((map_eq_zero _).mp (hGv.symm.trans (hv hG hGκw)))
  obtain ⟨x', hx'V, hx'⟩ : ∃ z ∈ V.obj K, IsCoordsWithUnit L z v := h_unit hv (.mk0 _ hbv)
  rwa [← hx'.ext hx]

/-- Let `w` be coordinates, with a unit entry, of the point of the chart `c`, and `κ` a map of its
ring to a field. The values `κ r` lie in any intermediate field `M` that contains every `κ (w i)`:
the point of `c` over the field comes from a point of `c` over `M`. -/
lemma New.Variety.EtaleChart.apply_mem_of_coords_mem {k : Type} [Field k] {R : CommRingCat}
    [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} {ι : Type} [Finite ι]
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    (c : EtaleChart d (algPointsOf k R Y)) {F : Type} [Field F] [Algebra k F]
      {κ : c.coordRing ⟶ of k F}
    {w : ι → c.coordRing} (hw : IsCoordsWithUnit L c.point w) (M : IntermediateField k F)
    (h_mem : ∀ i : ι, κ (w i) ∈ M) (r : c.coordRing) : κ r ∈ M := by
  have hg : IsCoordsWithUnit L (PointsIn.map κ c.point) (κ ∘ w) := hw.comp κ
  -- Where a polynomial `b`, non-zero at `κ ∘ w`, is a unit, the cone gives points of `c`.
  obtain ⟨b, hb, h_lift⟩ := hg.exists_mem_open_of_isUnit c.isOpenSubfunctor ⟨_, rfl⟩
  -- The coordinates read in `M` lie on the cone and make `b` a unit, so they come from a point `φ`
  -- of `c` over `M`.
  let v : ι → M := fun i ↦ ⟨κ (w i), h_mem i⟩
  have h_unit : IsUnit (aeval v b) := by
    simpa [v, ← map_ne_zero M.val, comp_aeval_apply, comp_def] using hb
  obtain ⟨z, ⟨⟨φ⟩, rfl⟩, hφ⟩ : ∃ z ∈ c.locus.obj (of k M), IsCoordsWithUnit L z v :=
    h_lift (.of_ker M.val 1 (by simp) .refl) h_unit
  -- `φ` followed by `M → F` and `κ` both give the point with coordinates `κ ∘ w`.
  have hφκ : φ ≫ ofHom M.val = κ := c.injective (of k F) <| by
    simp only [Functor.map_comp_apply]
    exact (hφ.comp (ofHom M.val)).ext hg
  rw [← hφκ]
  exact (φ.hom' r).prop

/-- `U` is an étale projection chart for `Λ` on the cone of `g`: its étale coordinates are the
values of `Λ 1`, …, `Λ n`, and it contains the field points of the cone over `[1 : q]`. -/
structure New.Variety.IsEtaleProjection {k : Type} [Field k] {R : CommRingCat} [Algebra R k]
    {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    {F : Type} [Field F] [Algebra k F] (g : ι → F) {n : ℕ}
    (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1) (U : EtaleChart n (algPointsOf k R Y))
    (w' : ι → U.coordRing) (q : Fin n → k) : Prop where
  /-- `w'` are homogeneous coordinates of the point of `U`, with a unit entry. -/
  isCoordsWithUnit : IsCoordsWithUnit L U.point w'
  /-- `w'` lies on the cone cut out by the homogeneous equations of `g`. -/
  isHomogeneousSolution : IsHomogeneousSolution k g w'
  /-- The form `Λ 0` takes the value `1` at `w'`. -/
  evalForms_zero : evalForms Λ w' 0 = 1
  /-- The étale coordinates of `U` are the values of `Λ 1`, …, `Λ n` at `w'`. -/
  coordinate_eq : U.coordinate = evalForms Λ w' ∘ succ
  /-- `U` contains the field points on the cone of `g` that `Λ` sends to `[1 : q]`. -/
  mem_locus : ∀ K : CommAlg k, IsField K → ∀ (x : PointsIn Y K) (v : ι → K),
    IsHomogeneousSolution k g v → evalForms Λ v = structureMap ∘ Fin.cons 1 q →
    IsCoordsWithUnit L x v → x ∈ U.locus.obj K

/-- A functor with a map `j` to a separated functor `X` that is injective on points is separated. -/
lemma New.Variety.isSeparatedFunctor_of_injective {k : Type} [CommRing k] {W X : CommAlg k ⥤ Type 1}
    [hX : IsSeparatedFunctor X] (j : W ⟶ X) (hj : ∀ A : CommAlg k, Function.Injective (j.app A)) :
    IsSeparatedFunctor W :=
  ⟨fun A y y' ↦ by
    simpa only [← (hj _).eq_iff, j.naturality_apply] using
      hX.exists_ideal A (j.app A y) (j.app A y')⟩
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.CrystallineFrobenius
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystallinity of p-adic cohomology of charted proper schemes and Frobenius congruences

The `p`-adic cohomology `New.Variety.ellAdicCohom` of a proper scheme `Y` is crystalline when `Y` is
charted (`New.Variety.IsCharted`) over a noetherian ring `R` that maps into the valuation ring of a
`p`-adic place of `Ω`, and over `Ω`. A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between
maps of proper schemes (`New.Variety.CongruenceRelation`) gives the same relation between the
operators on `New.Period.Bmax ⊗ Vⁿ(Y)`.

## Overview of this theory

Let `R` be a commutative ring and `Ω` a fixed algebraic closure of `ℚ` that is an `R`-algebra. Call
a scheme charted over a ring if it is built from charts étale over tori (`New.Variety.IsCharted`).
Let `Vⁿ(Y)` be `New.Variety.ellAdicCohom` for `ℓ = p`, that is, `ℚ_p ⊗ Hⁿ(Y_Ω, ℤ_p)`. A place above
`p` is given by a valuation ring `A` of `Ω` containing the image of `R`.

* `New.Variety.finite_and_primitive_comparison`: let `Y` be proper over `R` and charted over an
  algebraically closed field `Ω` mapping to `ℂ_p`. Let `M` be a module over the tilt `O♭` of
  `O_{ℂ_p}`, with `B ↦ B ⊗ M` acyclic along tilting at perfect `O♭`-algebras. Then the cohomology of
  `Y_Ω` commutes with flat extension of coefficients, and each `Hⁿ(Y_Ω, 𝔽_p)` is finite. If also `R`
  maps compatibly to `O_{ℂ_p}`, the cohomology of `Y_Ω` with coefficients (locally constant `O♭`)
  `⊗ M` maps bijectively to that of `S ↦ Y(S)`. Here `S` runs over the `p`-adic test rings
  (`New.Variety.PadicTest`), with coefficients `S♭ ⊗ M`.
* `New.Variety.exists_period_map`: let `R` map to `O_{ℂ_p}` compatibly with an embedding `Ω → ℚ̄_p`.
  Let `S` be a `p`-torsion-free, `p`-adically complete `A_inf`-algebra and `K` a flat `S`-algebra
  over `ℚ_p`, as in `IsPeriodRingPair`. There are `K`-linear maps from `K ⊗ Vⁿ(Y)` to `Hⁿ` of
  `T ↦ Y(T)` on test rings `T`, with coefficients built from `K` and `W(T♭)`. These maps are natural
  and Galois-compatible. They are bijective when `Y` is proper and charted over `Ω`.
* `New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel`: let `R` be noetherian, `K` a field,
  and `Y` proper and charted over `R` and over `Ω`. Then the decomposition group of `A` over `K`
  acts crystallinely on `Vⁿ(Y)`. Let `W` be proper and charted over `Ω`, with maps `uᵢ : W ⟶ Y`.
  Suppose that `∑ mᵢ [Frob^{aᵢ}(uᵢ x)] = 0` at the field-valued points `x` of the special fibre of
  `W`. Suppose also that each `γᵢ` in the decomposition group acts on the residue field as
  `x ↦ x ^ (1/p^aᵢ)`. Then `∑ mᵢ uᵢ^* ∘ linearFrob(γᵢ, aᵢ) = 0` on `Bmax ⊗ Vⁿ(Y)`.
* `New.Variety.exists_hasHodgeTateWeight`: let `Y` be proper, smooth of relative dimension `d` and
  charted over `Ω`. Let `E` be a field between `R` and `Ω`, and let `E → k → ℚ̄_p` be compatible,
  with a section `ε` of `k → ℚ̄_p`. Fix `h`, a proper `W`, and a class `x` in degree-`q` Hodge
  cohomology of `Y` over `E`. Then there are `v` in `ℂ_p ⊗ V^(q+h)(Y)` and an `ε`-semilinear map `Θ`
  with two properties. First, `v` has Hodge–Tate weight `h` for the decomposition group over `E`.
  Second, `hodgeTateMap h (u^* x) = Θ(u^* v)` for every `u : W ⟶ Y`.

These replace the primitive, crystalline and Hodge–Tate comparison theorems (Faltings, Scholze,
Bhatt–Morrow–Scholze) as used in `Lib.Shimura.Eigenspace`. There is no integral form, no Hodge–Tate
decomposition, and no identification with étale or crystalline cohomology.

`Descent` defines the test rings and proves acyclicity for almost coefficients. `Duality` on powers
of `ℙ¹`, with `Lib.Cohomology.SmoothBaseChange`, extends the comparison from a point to `Y`.
`Primitive` deduces the first result and lifts it to periods by `Completion`; the map is in
`HodgeTate.PeriodMap`. `Crystalline` uses `ToricTower` (roots of one unit at a time) for the
crystalline statement, and `CrystallineFrobenius` treats Frobenius. `HodgeTate` builds the
Hodge–Tate map.

## Main definitions and results

* `New.Variety.exists_cancels_frobPow_locally`: if p divides a power of z and a fixed power of z
  divides the image of 𝔴, then near each maximal ideal of a test the relation holds modulo z.

Notions from other files:
* `New.Variety.Cancels`: the integers m_i add up to zero on every fibre of a family v_i, that is, Σ
  m_i [v_i] = 0 in the free abelian group on the v_i.
* `New.Variety.CongruenceRelation`: Σ m_i [F_i u_i(x)] = 0 (`New.Variety.Cancels`) for every point x
  of W in a field of characteristic p that kills 𝔴, where F_i is the a_i-th iterate of Frobenius.
* `New.Period.Bmax`: The period ring B = B^+[1/μ] (Colmez's B_max, not Fontaine's B_cris), over
  which crystalline representations are defined.
* `New.Period.linearFrob`: β_{s,m}: a chosen B-linear endomorphism of B⊗T agreeing with φ^m
  j(s) ⊗ ρ(s) on D_pcris(T), if one exists (arbitrary otherwise).

## Relation to the literature

Known result: Congruence relation for the crystalline Frobenius. In the literature, characteristic
polynomials are compared through cycle classes. Here a relation among Frobenius twists of maps,
given on points of the special fibre, is carried directly to a relation among operators on
crystalline invariants. Source: Scholl, Motives for modular forms, 1990, Invent. Math. 100, §4.2.3,
through Katz–Messing, Some consequences of the Riemann hypothesis for varieties over finite fields,
1974, Invent. Math. 23, Thm 2(2); for the ramified base, Berthelot–Ogus, F-isocrystals and de Rham
cohomology I, 1983, Invent. Math. 72.
-/

/-!
## A Frobenius relation on p-adic tests modulo an element of O_C

A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between maps u_i : W → Y of proper R-schemes,
known at points x in fields that kill an ideal 𝔴 (`New.Variety.CongruenceRelation`), is carried over
to points with values in p-adic tests (`New.Variety.PadicTest`), modulo an element z of O_C.
-/

/-!
## Crystallinity and the Frobenius congruence relation

The period map of `New.Variety.exists_period_map` identifies `Bmax ⊗ Vⁿ(Y)` with cohomology on
`p`-adic tests. The classes that come from points over the period ring modulo its ideal
`New.Variety.pdIdeal` span it (`New.Variety.span_range_crysComparison_pull_eq_top`). On such classes
an operator is determined by how it moves those points. The trivial relation `[y] - [y] = 0` gives
Galois invariance.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.WittVector _root_.GRHReadable.New.Period _root_.Fact _root_.CharP _root_.GRHReadable.New.Variety.Comparison _root_.Algebra.TensorProduct _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.PadicTest _root_.ModuleCat.Algebra _root_.MulSemiringAction _root_.GRHReadable.Function _root_.Function _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.Set _root_.Set

/-- Let `σ` on `S` and a natural family `s` of ring maps both lie over `τ : A →+* A`. Then `σ ⊗ s`
is a natural family of ring maps between the base changes to `S`. -/
lemma exists_tensor_twist {C : Type*} {A S : Type} [Category C] [CommRing A] [CommRing S]
    [Algebra A S] {ψ : C ⥤ C} {Θ : C ⥤ CommAlg A} {τ : A →+* A} (σ : S →+* S)
    (hσ : ∀ a : A, σ (algebraMap A S a) = algebraMap A S (τ a))
    (s : ψ ⋙ Θ ⋙ forget₂ (CommAlg A) CommRingCat ⟶ Θ ⋙ forget₂ (CommAlg A) CommRingCat)
    (hs : ∀ (c : C) (a : A),
      s.app c (algebraMap A (Θ.obj (ψ.obj c)) a) = algebraMap A (Θ.obj c) (τ a)) :
    ∃ t :
          ψ ⋙ (Θ ⋙ algBaseChange S) ⋙ forget₂ (CommAlg S) CommRingCat ⟶
            (Θ ⋙ algBaseChange S) ⋙ forget₂ (CommAlg S) CommRingCat,
      ∀ (c : C) (a : S) (x : Θ.obj (ψ.obj c)),
      t.app c (a ⊗ₜ x) = σ a ⊗ₜ show Θ.obj c from s.app c x := by
  let t (c : C) : S ⊗[A] Θ.obj (ψ.obj c) →+* S ⊗[A] Θ.obj c :=
    mapRingHom (T := Θ.obj (ψ.obj c)) (T' := Θ.obj c) τ σ (s.app c).hom
      (RingHom.ext hσ) (RingHom.ext (hs c))
  have ht (c : C) (a : S) (x : Θ.obj (ψ.obj c)) :
      t c (a ⊗ₜ x) = σ a ⊗ₜ show Θ.obj c from s.app c x := mapRingHom_tmul ..
  refine ⟨⟨fun c ↦ CommRingCat.ofHom (t c), fun c d f ↦
    CommRingCat.hom_ext (tmul_ext fun a x ↦ ?_)⟩, ht⟩
  -- Naturality is checked on pure tensors, where it is the naturality of `s`; the base change of a
  -- map acts on `a ⊗ x` by `a ⊗ f x`.
  change t d (a ⊗ₜ[A] (Θ.map (ψ.map f)).hom x) = lTensor S (Θ.map f).hom (t c (a ⊗ₜ[A] x))
  rw [ht, ht]
  exact congrArg (σ a ⊗ₜ[A] ·) (s.naturality_apply f x)

/-- Let `R` be noetherian with a ring map `σ` to `O_C`, and let the image of the ideal `𝔭` of `R`
lie in the maximal ideal. For every `M` there are `x` in `O_C` and `N` such that `p` divides
`x ^ N` and `x ^ (M + 1)` divides the image of every element of `𝔭`. -/
lemma exists_dvd_pow_and_pow_dvd {p : ℕ} [ThePrime p] {R : Type} [CommRing R]
    [IsNoetherianRing R] (σ : R →+* OC) (𝔭 : Ideal R)
    (h𝔭 : 𝔭 ≤ (IsLocalRing.maximalIdeal OC).comap σ) (M : ℕ) :
    ∃ (x : OC) (N : ℕ), (p : OC) ∣ x ^ N ∧ ∀ r ∈ 𝔭, x ^ (M + 1) ∣ σ r := by
  -- `O_C` is a Bézout ring in which every element has an `(M + 1)`-th root: take `x ^ (M + 1)`
  -- generating the image of `𝔭`. It is not a unit, so `p` divides a power of `x`.
  obtain ⟨y, hy⟩ := IsBezout.isPrincipal_of_FG _ (𝔭.fg_of_isNoetherianRing.map σ)
  obtain ⟨x, rfl⟩ := IsAbsIntegrallyClosed.exists_pow_eq (M + 1) y
  have hx_nonunit : ¬IsUnit x := fun hx ↦
    map_le_of_le_comap h𝔭 (hy.ge (subset_span rfl)) (hx.pow _)
  obtain ⟨N, hN⟩ := OC.exists_dvd_pow hx_nonunit (NeZero.ne (p : OC))
  exact ⟨x, N, hN, fun r hr ↦ mem_span_singleton.mp (hy.le (mem_map_of_mem σ hr))⟩

/-- Let `e` embed `Ω` in `ℚ̄_p` and carry `R` into the integers (`hR`), compatibly with the actions
of `Γ` through `toGp` (`hj`), and let `𝔭` be the ideal of the elements of `R` whose image has norm
`< 1` (`h𝔭`). If `s` fixes `R` and `(toGp s, f)` is a Weil pair, then `z ^ p ^ f = z` on `R ⧸ 𝔭`. -/
lemma pow_pow_eq_of_isWeilPair {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    {e : Ω →+* PadicAlgCl p} (hR : ∀ r : R, algebraMap R Ω r ∈ (intQpBar p).comap e)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (hj : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) {𝔭 : Ideal R}
    (h𝔭 : ∀ r : R, r ∈ 𝔭 ↔ ‖e (algebraMap R Ω r)‖ < 1) {s : Γ} {f : ℕ}
    (hs : IsWeilPair (toGp s) f) (z : R ⧸ 𝔭) :
    z ^ p ^ f = z := by
  -- `s` fixes `r`, and `s⁻¹`, a Frobenius for `p ^ f`, moves `r` to `r ^ p ^ f` modulo `𝔭`.
  obtain ⟨r⟩ := z
  refine Ideal.Quotient.eq.mpr ?_
  simpa [← map_inv, h𝔭, hj, norm_sub_rev] using
    hs.2 _ ((New.intQpBar p).valuation_le_one ⟨_, hR r⟩)

end New.Variety
end GRHReadable
end


