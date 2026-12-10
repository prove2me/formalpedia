-- Prove2me | Definitions.hex_ee.hex_c0.Def_GRHReadableT103
-- name    : GRHReadableT103
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:33:04.882388+00:00
-- url     : https://prove2.me/theorems/eec0650d-a2d0-5ecd-925c-587e527cdd0b
-- title:
--   Definitions bundle GRHReadableT103 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 23 declarations of that development: 4 definitions, 1 inductive type or structure and 18 theorems. The definitions and types are `GRHReadable.New.ThetaFamily.IsModelledOn`, `GRHReadable.New.Variety.IsBallFamily`, `GRHReadable.New.Variety.formReflection`, `GRHReadable.New.Variety.positiveBall`, `GRHReadable.New.Variety.unitsExtClass`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Hodge.FixedPointFormula`, `Lib.Cohomology.PointClass.LinearIndependence`, `Lib.Cohomology.PointClass.ProjectiveNonvanishing`, `Lib.Cohomology.PointClass.ProjectiveSpace`, `Lib.Cohomology.ProjectiveLine.PerfectLine`, `Lib.Cyclotomic.Kolyvagin.DerivativeCocycles`, `Lib.PadicComparison.HodgeTate.GaloisWeight`, `Lib.PadicComparison.HodgeTate.Map`, `Lib.Shimura.ThetaModuli.FamilyFromPoints`, `Lib.Shimura.Uniformisation.BallModel`.
--
--   **Imports.** It imports the bundles `GRHReadableT077`, `GRHReadableT082`, `GRHReadableT084`, `GRHReadableT085`, `GRHReadableT086`, `GRHReadableT087` and `GRHReadableT088` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT120`, `GRHReadableT121`, `GRHReadableT122` and `GRHReadableT124`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_4b.hex_42.Def_GRHReadableT082
import Definitions.hex_7a.hex_66.Def_GRHReadableT084
import Definitions.hex_1e.hex_53.Def_GRHReadableT085
import Definitions.hex_81.hex_8f.Def_GRHReadableT086
import Definitions.hex_08.hex_9d.Def_GRHReadableT087
import Definitions.hex_17.hex_55.Def_GRHReadableT088

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.FixedPointFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAdditiveModuleCatAddCommGrpCatModuleCoeff _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeffActionPadicTestGenericCoeff _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.isSeparatedFunctor_algPointsOf _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.relFreeAb end GRHReadable.New.Variety.relFreeAb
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

/-!
## Local terms of the diagonal class at simple coincidences

The pull-back of the diagonal class along the twisted graph `scaledGraph t u c` is a sum of point
classes over the coincidences of `u` and `c`. Near one coincidence the computation is the
transformation law `New.Variety.symbolClass_transformation` for Grothendieck symbols.
-/

section FixedPointFormula

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.TrivSqZeroExt _root_.CommAlgCat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.HodgeTest _root_.Field

variable {k : Type} [Field k] [CharZero k] {d : ℕ} {W X : CommAlg k ⥤ Type 1}

/-- If `X` has an atlas of dimension `d`, the class of every `k`-point `z` of `X` is the pull-back
of one class `δ` on `X × X` along `x ↦ (z, x)`. -/
lemma exists_map_lift_constMap_eq_pointClass [HasAtlas d X] :
    ∃ δ : HodgeH (freeAb.obj (X ⊗ X)) d, ∀ z : X.obj (of k k),
      HodgeH.map (freeAb.map (lift (constMap z) (𝟙 X))) δ = pointClass d z := by
  obtain ⟨δ, hδ⟩ := exists_diagonal_pointClass (d := d) (X := X)
  exact ⟨δ, fun z ↦ let ⟨_, h_cl, _⟩ := hδ z; h_cl⟩

/-- Two `k`-points of `X` at which all maps from `X` to the affine line take the same value have
the same class. -/
lemma pointClass_eq_of_functions_eq [HasAtlas d X] {z z' : X.obj (of k k)}
    (h_val : ∀ g : X ⟶ affineSpace k 1, (g (of k k) z).down 0 = (g (of k k) z').down 0) :
    pointClass d z = pointClass d z' := by
  -- `pointClass d z` is the pull-back of one class `δ` along `lift (constMap z) (𝟙 X)`; by the
  -- Künneth formula `δ` is a sum of products `x × y`, so it is enough to compare their pull-backs.
  obtain ⟨δ, hδ⟩ := exists_map_lift_constMap_eq_pointClass (d := d) (X := X)
  rw [← hδ z, ← hδ z']
  refine AddMonoidHom.eqOn_closureM (f := H.map _ _ d) (g := H.map _ _ d) ?_ (kunneth δ)
  rintro _ ⟨a, b, hab, x, y, rfl⟩
  -- The pull-back of `x × y` is the product of the restriction of `x` to the point with `y`.
  let γ := freeAb.map (λ_ (sqZeroExt ⋙ X)).inv ≫ freeAb.prod (sqZeroExt ⋙ 𝟙_ _) (sqZeroExt ⋙ X)
  have pull_prod (w : X.obj (of k k)) :
      H.map hodgeCoeff (sqZeroExt.whiskerLeft (freeAb.map (lift (constMap w) (𝟙 X)))) d
          (HodgeH.map (freeAb.prod X X) (cup exteriorAlg.mulPairing x y hab :)) =
        H.map _ γ d (cup exteriorAlg.mulPairing
          (H.map hodgeCoeff (freeAb.map (sqZeroExt.whiskerLeft (constMap (W := 𝟙_ _) w))) a x)
          (H.map _ (𝟙 _) b y) hab) :=
    (HodgeH.map_comp ..).symm.trans
      (cup_map exteriorAlg.mulPairing x y hab _ _ (freeAb.hom_ext (Y := _ ⋙ _)))
  refine (pull_prod z).trans (.trans ?_ (pull_prod z').symm)
  rw [map_constMap_eq_of_forall_affine_eq h_val]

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

section PointClassProduct

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor _root_.GRHReadable.New.Variety.relFreeAb

set_option backward.isDefEq.respectTransparency false

/-- Over a field `k` of characteristic `0`, let `X` and `Y` have atlases of dimensions `d` and `1`.
Let `z` be a `k`-point of `X × Y`. Take the classes of `z.1` and `z.2` and multiply them with the
wedge product of coefficients. Pull the product back along `ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y]`. The result is
the class of `z`, in degree `d + 1` of the Hodge cohomology of `X × Y`. -/
lemma New.Variety.IsPointSum.cup_pointClass {k : Type} [Field k] [CharZero k] {d : ℕ}
    {X Y : CommAlg k ⥤ Type 1} [HasAtlas d X] [HasAtlas 1 Y] (z : (X ⊗ Y).obj (CommAlgCat.of k k)) :
    HodgeH.map (freeAb.prod X Y)
        (cup (exteriorAlg (k := k)).mulPairing (pointClass d z.1) (pointClass 1 z.2)
          (add_comm 1 d)) =
      pointClass (d + 1) z := by
  -- The product of the local classes `x`, `y` of `z.1`, `z.2` is a class relative to
  -- `U = (X ∖ z.1) × Y ∪ X × (Y ∖ z.2)`. By excision we compare it with a local class `ξ` of `z` on
  -- the product chart, where both come from the universal symbol `symbolClass`, by
  -- `symbolClass_succ`. By `exists_isPointSum_singleton` local classes exist, and `pointClass` is
  -- the image of any of them.
  obtain ⟨x, x_pt⟩ : ∃ x : HodgeH (relFreeAb (offPoints {z.1})) d, IsPointSum {z.1} 1 x :=
    exists_isPointSum_singleton z.1
  obtain ⟨y, y_pt⟩ : ∃ y : HodgeH (relFreeAb (offPoints {z.2})) 1, IsPointSum {z.2} 1 y :=
    exists_isPointSum_singleton z.2
  have cl_fst : pointClass d z.1 = .map (π _) x := x_pt.map_eq_pointClass.symm
  have cl_snd : pointClass 1 z.2 = .map (π _) y := y_pt.map_eq_pointClass.symm
  -- Charts `a ∋ z.1`, `b ∋ z.2` and functions `g`, `g'` on them that cut out these points, with
  -- `x = [dg / g]` on `a` and `y = [dg' / g']` on `b`.
  obtain ⟨a, g, ha, hx⟩ := x_pt z.1 rfl
  obtain ⟨b, g', hb, hy⟩ := y_pt z.2 rfl
  let G : Fin (d + 1) → (a.prod b).coordRing := Fin.snoc (g · ⊗ₜ 1) (1 ⊗ₜ g' 0)
  -- The equations `g` and `g'` together cut out `z` in the product chart.
  have cut : CutsOutLocus (X ⊗ Y) (ComesFromPoints {z}) (a.prod b).point G := fun _ α ↦ by
    refine .symm (exists_eq_left.trans (Prod.ext_iff.trans ?_))
    simpa -dsimp [G, ComesFromPoints, Ideal.span_le, Set.subset_def, and_comm] using!
      ((hx.1 _ (_ ≫ α)).and (hy.1 _ (_ ≫ α))).symm
  obtain ⟨ξ, ξ_local, ξ_pt⟩ :=
    (a.prod b).exists_isLocalSymbol cut ((range_pointMap_prod ..).ge _ ⟨ha, hb⟩)
  let U : Subfunctor (X ⊗ Y) :=
    (offPoints {z.1}).preimage (fst X Y) ⊔ (offPoints {z.2}).preimage (snd X Y)
  -- A point that avoids `z.1` or `z.2` in its coordinate avoids `z`.
  have hU : U ≤ (offPoints (X := X ⊗ Y) {z}).preimage (𝟙 _) := by
    rintro _ _ (h | h) _ _ hK ⟨_, ⟨⟩, e⟩ <;> exact h _ _ hK ⟨_, rfl, by injections⟩
  let η : HodgeH (relFreeAb U) (d + 1) :=
    HodgeH.map (relFreeAb.prod ..) (cup exteriorAlg.mulPairing x y (add_comm 1 d) :)
  have η_eq : η = ξ.map (relFreeAb.map (𝟙 _) hU) := by
    -- A point off the product chart is off `a` or off `b`, so it has a neighbourhood in `U`.
    have near (K) (hK : IsField K.1) (q) (hq : q ∉ (a.prod b).locus.obj K) :
        ∃ O, IsOpenSubfunctor O ∧ q ∈ O.obj K ∧ O ≤ U := by
      obtain hq | hq := not_and_or.1 fun h ↦ hq ((range_pointMap_prod a b).ge K h)
      · obtain ⟨O, hO_open, hqO, hO_le⟩ := exists_isOpenSubfunctor_le_offPoints ha hK hq
        exact ⟨_, hO_open.preimage _, hqO, fun _ _ h ↦ .inl (hO_le _ h)⟩
      · obtain ⟨O, hO_open, hqO, hO_le⟩ := exists_isOpenSubfunctor_le_offPoints hb hK hq
        exact ⟨_, hO_open.preimage _, hqO, fun _ _ h ↦ .inr (hO_le _ h)⟩
    -- By excision it suffices to compare pull-backs to the product chart. That of `η` is the
    -- product of the symbols of `g ⊗ 1` and `1 ⊗ g'` (`pull_cup_along_pair`, `hx`, `hy`).
    refine (hodge_excision (a.prod b).isOpenSubfunctor near (by rfl) _).1
      ((pull_cup_along_pair ..).trans
        ((congrArg _ (congrArg₂ (fun u v ↦ cup _ u v _) (hx.map _).2.2 (hy.map _).2.2)).trans ?_))
    change _ =
      (ξ.map (relFreeAb.map (𝟙 _) hU)).map (relFreeAb.map (pointMap (a.prod b).point) le_rfl)
    -- Read `pull_cup_along_pair` backwards: this is the pull-back, along `(g ⊗ 1, 1 ⊗ g')`, of the
    -- product of the universal symbols on `𝔸^d × 𝔸^1`.
    erw [one_smul, one_smul, ← pull_cup_along_pair]
    -- `symbolClass_succ` turns the product into `[dG / G]`, the pull-back of `ξ` by `ξ_local`.
    simpa -dsimp [G, (symbolClass_succ ..).2, ← HodgeH.map_comp, pointMap_comp] using!
      congr($(ξ_local.2.2).map (relFreeAb.map (𝟙 (reprBy _)) fun K _ h ↦ hU K h)).symm
  rw [cl_fst, cl_snd]
  -- The left side is the image of `η`, hence of `ξ`, in the cohomology of `X ⊗ Y`.
  refine (cup_map _ _ _ _ (whiskerLeft _ (π _)) (whiskerLeft _ (π _)) rfl).symm.trans
    ((HodgeH.map_comp (π U) (relFreeAb.prod ..) _).trans ((congrArg _ η_eq).trans ?_))
  simp [← HodgeH.map_comp, π_map, ξ_pt.map_eq_smul_pointClass]

end PointClassProduct
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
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

/-! ### The map `ℙ^d × ℙ¹ → ℙ^(d+1)` -/

/-- Let `v`, `u` be unimodular vectors over a local algebra over a field of characteristic `0`, with
`(u 1 - i * u 0) * v i = 0` for all `i`. Then, with the points `affinePoint` taken over `k` and
carried to `A` by `structureMap` (the map `k → A`), for some `j` the point `[v]` is the `j`-th
coordinate point and `[u] = [1 : j]`. -/
lemma exists_eq_map_affinePoint_of_mul_eq_zero [CharZero k] [IsLocalRing A] {u : Fin 2 → A}
    (hv : span (Set.range v) = ⊤) (hu : span (Set.range u) = ⊤)
    (h_mul_eq_zero : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    ∃ j : Fin (d + 1),
      (mk v hv, mk u hu) =
        (projSpace k d ⊗ projSpace k 1).map structureMap (affinePoint j 0, affinePoint 0 ![j]) := by
  obtain ⟨j, hj, hu0, hu1, h_zero⟩ := exists_isUnit_coord_of_mul_eq_zero hv hu h_mul_eq_zero
  refine ⟨j, Prod.ext ?_ ?_⟩
  · -- `v` is `v j` times the `j`-th coordinate vector, as its other entries vanish.
    show mk v hv = (projSpace k d).map structureMap (affinePoint j 0)
    rw [map_mk]
    refine (mk_eq_mk_iff_exists_unit.mpr ⟨hj.unit, ?_⟩).symm
    simp [_root_.funext_iff, j.forall_iff_succAbove, h_zero]
  · -- `u` is `u 0` times `(1, j)`.
    show mk u hu = (projSpace k 1).map structureMap (affinePoint 0 ![j])
    rw [map_mk]
    refine (mk_eq_mk_iff_exists_unit.mpr ⟨hu0.unit, ?_⟩).symm
    simp [_root_.funext_iff, ← hu1, mul_comm]

end New.Variety.projSpace

end ProjectiveSpace

/-!
## Injectivity of pull-back along a Noether normalisation

The proof of `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective` is a transfer
argument (`New.Variety.exists_transfer_map`) over the Galois hull
`New.Variety.CutsOutLocus.IsNoetherNormalization.exists_galois_closure`; its two density conditions
are checked near each maximal ideal of a test ring.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.PerfectLine
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The perfect projective line glued from two perfect discs has the cohomology of a point

The perfect projective line on p-adic tests S is a model on which classes on ℙ¹ are computed. Its
two discs are represented in the tilt S^♭ by O^♭[ℚ≥0], and its torus by O^♭[ℚ].

* `New.Variety.PerfectLine.gluing`: the gluing map ℤ[torus ⊔ point] → ℤ[two discs]; it is injective
  (a monomorphism). Its cokernel plays the role of the perfect line with the point ∞ killed.
* `New.Variety.PerfectLine.oneSub_comp_gluing`: the operators 1 − (T^s ↦ χ(s) T^s) commute with the
  gluing map.
* `New.Variety.PerfectLine.isCohomEquiv_gluing_tilt`,
  `New.Variety.PerfectLine.isCohomEquiv_gluing_generic`: over each test c the gluing map induces
  bijections on cohomology. This holds for coefficients G(S^♭), where G is built from an O^♭-module
  N and is assumed acyclic on perfect rings. It also holds for S[1/p].
* `New.Variety.PerfectLine.subsingleton_H_cokernel_gluing`: then M ⊗ cokernel has no cohomology, for
  every M with flat values.

Idea: all cohomology is in degree 0, where the map is the splitting of a Laurent polynomial into two
parts according to the sign of the exponent. `New.Period.OFlat` is O^♭, the tilt of the ring of
integers O_C of ℂ_p.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A). ℤ[Y] has flat base change (`HasFlatBaseChange`) when tensoring by a
  flat module M commutes with its cohomology with module coefficients.

## Relation to the literature

Known; see `Lib.Cohomology.ProjectiveLine.ConstantLineFormula` for sources.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.AddMonoidAlgebra _root_.GRHReadable.New.Period _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.New.Variety.PadicTest _root_.NNRat
open _root_.CommAlgCat hiding of

namespace PerfectLine

variable {p : ℕ} [ThePrime p]
  (χ : Multiplicative ℚ →* OFlat) {S : Type} [AddCommMonoid S]
  (f : S →+ ℚ) (g : ℚ≥0 →+ ℚ) {b b' : CommAlg OFlat} (a : ULift.{1} Bool)
  (X : PadicTest ⥤ Type 1 := onePointFunctor PadicTest)

/-! ### The discs, the torus and the gluing map -/

variable (B : ULift.{1} Bool → CommAlg OFlat)
  (ψ : CommAlg OFlat ⥤ CommAlg OFlat := 𝟭 (CommAlg OFlat))

variable {B : ULift.{1} Bool → CommAlg OFlat} (Δ : ∀ b : ULift.{1, 0} Bool, B b ⟶ B b)
  {N : ModuleCat OFlat}

/-! ### Origins, the operator 1 − Δ, and injectivity of the gluing map -/

open _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.LinearEquiv _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison

/-- For every test `c`, the gluing map formed with the algebras `c^♭ ⊗ B` induces bijections on
cohomology with coefficients in `genericCoeff`, the coefficients S ↦ S[1/p]. -/
lemma isCohomEquiv_gluing_generic (c : PadicTest) :
    IsCohomEquiv genericCoeff (gluing (tensorLeft (tilt c))) := by
  -- `isCohomEquiv_tensorCoeff_gluing` gives the claim for the coefficients `S ↦ S^♭ ⊗ N ⊗ 𝔪`, where
  -- `N = O^♭ ⊗_{A_inf} O_C` is killed by `p^♭` and `𝔪` is the maximal ideal of `O^♭`.
  -- `CoeffCompBijective.periodAlg_of_almostCoeff` lifts it to `ℂ_p ⊗ (O_C ⊗ W(S^♭))^`, which is
  -- `genericCoeff` by `exists_periodAlg_iso_genericAlg`.
  let α : freeAb (tiltPointsSum pointOrTorus (tensorLeft (tilt c))) ⟶
      𝟭 PadicTest ⋙ freeAb (twoDiscs (tensorLeft (tilt c))) :=
    gluing (tensorLeft (tilt c))
  have h_tilt : CoeffCompBijective (𝟙 (𝟭 _ ⋙ tilt)) α (almostCoeff (OFlat ⊗[Ainf] OC)) :=
    (coeffCompBijective_id_iff_restrict (.refl _)).2 (isCohomEquiv_tensorCoeff_gluing c
      (isAcyclicOnPerfect_almostCoeff isPeriodRingPair_OC.pFlat_smul_eq_zero)).bij
  have h_lift :
      CoeffCompBijective (𝟙 (𝟭 _ ⋙ tilt)) α (asModules (periodAlg OC) ⋙ tensorWith ℂ_[p] ℂ_[p]) :=
    .periodAlg_of_almostCoeff (hasFlatBaseChange_freeAb_twoDiscs c) isPeriodRingPair_OC
      (fun _ ↦ by apply hasFlatBaseChange_freeAb_tiltPointsSum_pointOrTorus c)
      isPerfectTorsionFree_tilt isPerfectTorsionFree_tilt h_tilt
  obtain ⟨θ, -⟩ := exists_periodAlg_iso_genericAlg (p := p)
  -- `by exact` delays elaborating `θ` until the expected type is known.
  exact ((coeffCompBijective_id_iff_restrict (by exact θ)).1 h_lift).eqv

end PerfectLine

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.Map
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- `restrictToPairs` is natural in `N`: for `α : N' ⟶ N`, restricting the pull-back of `x` along
`α` gives `PairH.map α` of the restriction of `x`. -/
lemma restrictToPairs_map {n : ℕ} (α : N' ⟶ N) (x : H (genericOver ⋙ N) genericCoeff n) :
    restrictToPairs (H.map genericCoeff (genericOver.whiskerLeft α) n x) =
      PairH.map α (restrictToPairs x) := by
  -- restriction to pairs commutes with precomposition by the class of `α`
  have h_nat :
      comp ((Ext.mk₀ α).mapExactFunctor (restrictAlong pairAlg)).toTotalH (restrictToPairs x) =
        restrictToPairs (N := N')
          (((Ext.mk₀ α).mapExactFunctor (restrictAlong genericOver)).comp x (zero_add n)) :=
    Comparison.pull_comp_restrictAlong (.mk₀ α) x (zero_add n)
  show restrictToPairs ((Ext.mk₀ (genericOver.whiskerLeft α)).comp x (zero_add n)) =
    comp (Ext.mk₀ (pairAlg.whiskerLeft α)).toTotalH (restrictToPairs x)
  simpa [Ext.mapExactFunctor_mk₀] using h_nat.symm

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
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveNonvanishing
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.PerfectLine end GRHReadable.New.Variety.PerfectLine
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.thickeningOver end GRHReadable.New.Variety.thickeningOver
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

section KummerSymbol

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.thickeningOver

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

/-- On `p`-adic tests the sequence `0 → T → Bˣ → Tˣ → 0` is short exact: its first map is
`t ↦ 1 - μ t` (`New.Variety.thickeningOver.oneSubMu`), its second is induced on units by the
projection `New.Variety.thickeningOver.proj : B → T`, and `w` says that their composite is zero. -/
lemma thickeningOver.shortExact_oneSubMu :
    ∃ w : oneSubMu ≫ Functor.whiskerRight proj (forget₂ (CommAlg k) CommRingCat ⋙ Gm) = 0,
      ShortComplex.ShortExact
        ⟨oneSubMu, Functor.whiskerRight proj (forget₂ (CommAlg k) CommRingCat ⋙ Gm), w⟩ := by
  -- At each test `c` the additive sequence `0 → T → B → T → 0` of `mulMu` and `proj` is exact.
  choose h_surj h_inj h_exact using exact_mulMu_proj (k := k)
  refine shortExact_of_app (fun c ⟨s⟩ ⟨t⟩ h_eq ↦ ?_) (fun c ⟨u⟩ ↦ ?_) fun c ⟨u⟩ ↦ ?_
  · -- `1 - μ s = 1 - μ t` forces `s = t`.
    exact congrArg ULift.up (h_inj c (sub_right_injective (Gm.ext.mp h_eq)))
  · -- Exactness applied to `1 - u`: the units with image `1` are those of the form `1 - mulMu t`.
    have : Nonempty (genericOver (k := k) |>.obj c) := ⟨0⟩
    have : Nonempty (PadicTest.genericAlg.obj c) := ⟨0⟩
    have h_one : proj c u.val = 1 ↔ ∃ t, 1 - mulMu c t = u.val := by
      simpa [sub_eq_zero.trans eq_comm, eq_comm.trans sub_eq_iff_comm] using h_exact c (1 - u.val)
    refine .trans ?_ ULift.exists.symm
    -- `using!`: `Gm.map` of `proj` and `oneSubMu` agree with `h_one` only after unfolding.
    simpa [Gm.ext] using! h_one
  · -- A lift `b` of the unit `u` is a unit, as the kernel has square zero.
    obtain ⟨b, hb⟩ : ∃ b : thickeningOver.obj c, proj c b = u.val := h_surj c u.val
    have h_unit : IsUnit b := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, c.ker_thickeningProj_sq⟩).mp
      (.of_map (RingHom.quotientKerEquivOfSurjective (h_surj c)) _ ⟨u, hb.symm⟩)
    exact ⟨⟨h_unit.unit⟩, Gm.ext.mpr hb⟩

/-- Let `ω` be a form on `𝔸¹ ∖ 0` over Hodge tests that sends a point `a + m` to a one-form `w`
with `a • w = m`, so that `ω = dT / T` (such an `ω` is given by `New.Variety.symbolClass_one`). On
Hodge–Tate pairs, the pull-back of `ω` followed by one contraction
(`New.Variety.HodgeTatePair.contractionPow 1`) is the pull-back of the class of the extension
`0 → T → Bˣ → Tˣ → 0` (`New.Variety.thickeningOver.shortExact_oneSubMu`) along the coordinate
`New.Variety.Gm.ofCoord`. -/
lemma pull_mk₀_comp_contractionPow_one_eq_pull_extClass_oneSubMu
    (ω : HodgeTest.sqZeroExt ⋙ freeAb.obj (unimodular (k := k) (d := 1)).toFunctor ⟶ hodgeCoeff)
    (hω : ∀ (c : HodgeTest k)
        (v : (unimodular (k := k) (d := 1)).toFunctor.obj (HodgeTest.sqZeroExt.obj c)),
      ∃ w : c.Index → c.baseAlg, (v.val.down 0).fst • w = (v.val.down 0).snd ∧
        ω.app c (FreeAbelianGroup.of v) = ⟨ExteriorAlgebra.ι c.baseAlg w⟩) :
    comp
        ((Comparison.restrict HodgeTatePair.toHodgeTest hodgeCoeff).pull
          (Functor.whiskerRight HodgeTatePair.toSqZero
            (freeAb.obj (unimodular (k := k) (d := 1)).toFunctor)) 0 (.mk₀ ω)).toTotalH
        (HodgeTatePair.contractionPow 1) =
      ((Comparison.restrict HodgeTatePair.toTest genericCoeff).pull
        (Functor.whiskerRight HodgeTatePair.toGeneric
          (freeAb.obj (unimodular (k := k) (d := 1)).toFunctor)) 1
        (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1
          shortExact_oneSubMu.2.extClass)).toTotalH := by
  -- Both sides are computed by explicit cocycles on pairs.
  let N : CommAlg k ⥤ AddCommGrpCat := freeAb.obj (unimodular (k := k) (d := 1)).toFunctor
  let α : HodgeTatePair.pairAlg ⋙ N ⟶ HodgeTatePair.toHodgeTest ⋙ hodgeCoeff :=
    Functor.whiskerRight HodgeTatePair.toSqZero N ≫ HodgeTatePair.toHodgeTest.whiskerLeft ω
  simp [Comparison.pull, H.map, H.push, Abelian.Ext.toTotalH, Functor.mapExtAddHom,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_extClass]
  -- The left side is `α` (the form `ω` on pairs), then one contraction, then the projection
  -- `HodgeTatePair.contractionPow 0` of `⋀ M` to degree zero; with `D` below it is the class of the
  -- cocycle `D` (the form `ω`, then contraction along `f`), followed by that projection.
  show TotalH.comp (TotalH.homClass α)
      (TotalH.comp HodgeTatePair.contractionCocycle.cohomClass (HodgeTatePair.contractionPow 0)) = _
  let D : Cocycle (HodgeTatePair.pairAlg ⋙ N) HodgeTatePair.formCoeff :=
    ⟨fun {c d} f ↦ α.app c ≫ HodgeTatePair.contractionCocycle.component f,
      -- `↓`: without it, simp leaves the naturality square of `α` open.
      by simp [Cocycle.cocycle_comp, ↓NatTrans.naturality_assoc]⟩
  -- `α` carries `D` to the contraction cocycle (`New.Variety.Cocycle.cohomClass_naturality`).
  have h_nat : D.cohomClass.comp (TotalH.homClass (𝟙 _)) =
      pullbackAlong α HodgeTatePair.contractionCocycle.cohomClass :=
    D.cohomClass_naturality _ α (𝟙 _) fun c d f ↦ (Category.comp_id _).symm
  rw [comp_assoc_of_eq h_nat.symm, comp_id]
  -- `erw`: the right side is type-correct only up to unfolding `ShortComplex.map`, so `rw` fails.
  erw [← pullbackAlong_of]
  -- A unit of `B ×_T (T ⊕ M)` has a first component in `Bˣ`, which lifts its image in `Tˣ`. By
  -- `Cocycle.cohomClass_comp_eq_extClass` it remains to check that this is a lift, and that its
  -- failure to be natural in the pair is the cocycle `D`, carried into `Bˣ`.
  refine Cocycle.cohomClass_comp_eq_extClass _
    (shortExact_oneSubMu.2.map_of_exact (restrictAlong _)) _ _
    (fun _ ↦ Gm.ofCoord _ ≫ Gm.map (CommRingCat.ofHom (.pullbackFst ..))) (fun X ↦ ?_)
    fun X Y f ↦ hom_ext (FreeAbelianGroup.lift_ext _ _ fun ⟨⟨v⟩, hv⟩ ↦ ?_)
  · -- On a point `(b, t)` of `B ×_T (T ⊕ M)`, `proj b` is the first component of `t`.
    simp [← Functor.map_comp]
    congr with ⟨⟨b, t⟩, h_pullback⟩
    exact h_pullback
  · -- On the unit `v 0 = a + m`, `ω` takes the value `w` with `a • w = m`. The lift at `Y` is
    -- the image under `f` of the lift at `X`, times `1 + mulMu t` for the contraction `t` of `w`.
    obtain ⟨w, hw_smul, hω_app⟩ :=
      hω (HodgeTatePair.toHodgeTest.obj X) ⟨_, unimodular.map (HodgeTatePair.toSqZero X) hv⟩
    simp [D, α, ← Functor.map_comp]
    -- `erw`: the terms match `hω_app` and `Gm.ext` only up to unfolding `ShortComplex.map`.
    erw [hω_app, ← sub_eq_iff_eq_add', freeAb.desc_of, Gm.ext]
    change _ *
      (1 - mulMu (HodgeTatePair.toTest.obj Y)
        (-ExteriorAlgebra.algebraMapInv (contraction f.2 (.ι _ w)))) = _ + _
    -- `mulMu` is linear over `B` (`mulMu_proj_mul`); `v 0 = (b, a + m)` with `proj b = a` (the
    -- fibre product condition) and `m = a • w` (`hw_smul`).
    -- `erw`: `rw` finds no instance of `proj.naturality_apply`, which matches only up to unfolding.
    erw [mul_one_sub, ← mulMu_proj_mul, proj.naturality_apply, (v 0).2, ← hw_smul, map_smulₛₗ]
    -- After unfolding `contraction`, both sides read `f b + mulMu (f a * f w)`, through maps of
    -- pairs that agree by definition.
    simp [contraction]
    rfl

/-- The Hodge–Tate map on `[dT / T]` in dimension one: `λ₁ [dT / T]` is the image under
`New.Variety.restrictToPairs` of a degree-two class on `p`-adic tests. This class is the Yoneda
product of the boundary class of the pair `(𝔸¹, 𝔸¹ ∖ 0)` (the extension class of
`0 → ℤ[𝔸¹ ∖ 0] → ℤ[𝔸¹] → ℤ[𝔸¹] / ℤ[𝔸¹ ∖ 0] → 0`, restricted to tests) with the class of the
extension `0 → T → Bˣ → Tˣ → 0` of `New.Variety.thickeningOver.shortExact_oneSubMu`, pulled back
along the coordinate `New.Variety.Gm.ofCoord`. -/
lemma hodgeTateMap_symbolClass :
    hodgeTateMap 1 symbolClass =
      restrictToPairs
        (relFreeAb.shortExact unimodular
          |>.2
          |>.map_of_exact (restrictAlong genericOver)
          |>.extClass.comp
            (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1
              shortExact_oneSubMu.2.extClass)
            rfl) := by
  -- Both sides are boundaries for the pair `(𝔸¹, 𝔸¹ ∖ 0)`, so it suffices to compare two degree-one
  -- classes on `𝔸¹ ∖ 0`: the contraction of `ω = dT / T` and the class of the extension of units
  -- pulled back along `Gm.ofCoord`. `hθ` says that the symbol is the boundary of `ω`.
  obtain ⟨ω, hω, hθ⟩ := symbolClass_one k
  -- Compose the comparison on `𝔸¹ ∖ 0` with the boundary class of the pair, which commutes with
  -- restriction (`New.Variety.Comparison.pull_comp_restrictAlong`), on the Hodge side and on the
  -- side of tests. Up to `hθ`, `h_chain` is the goal with `hodgeTateMap` and `restrictToPairs`
  -- unfolded.
  have h_chain := (comp_assoc_of_eq
      (Comparison.pull_comp_restrictAlong (relFreeAb.shortExact unimodular).2.extClass (.mk₀ ω)
        (rfl : 1 + 0 = 1)) _).symm.trans
    ((congrArg _ (pull_mk₀_comp_contractionPow_one_eq_pull_extClass_oneSubMu ω hω)).trans
      (Comparison.pull_comp_restrictAlong (relFreeAb.shortExact unimodular).2.extClass _
        (rfl : 1 + 1 = 2)))
  simpa [hθ, Abelian.Ext.mapExactFunctor_extClass, hodgeTateMap, restrictToPairs] using h_chain

end New.Variety

end KummerSymbol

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

/-- Let `V` be covered by charts of dimension one (`New.Variety.IsChartCovered 1 V`) and `U` an
open subfunctor of `V`. Then restriction from `p`-adic tests to Hodge–Tate pairs is bijective
(`New.Variety.PairRestrictBijective`) on the cohomology of `relFreeAb U = ℤ[V] / ℤ[U]`. -/
lemma pairRestrictBijective_relFreeAb_of_isOpenSubfunctor {V : CommAlg k ⥤ Type 1}
    {U : Subfunctor V} [hV : IsChartCovered 1 V] (hU : IsOpenSubfunctor U) :
    PairRestrictBijective (relFreeAb U) := by
  -- Two out of three in the sequence `0 → ℤ[U] → ℤ[V] → relFreeAb U → 0`: the property holds for
  -- `ℤ[V]`, and for `ℤ[U]` since `U` is again covered by charts.
  have hU_charts : IsChartCovered 1 U.toFunctor := hV.comap U.ι (by simpa using hU)
  have h_closed : IsClosedClass fun N : CommAlg k ⥤ AddCommGrpCat ↦ PairRestrictBijective N :=
    (Comparison.restrict HodgeTatePair.toTest genericCoeff).isClosedClass HodgeTatePair.toGeneric
  exact (h_closed.right _ (relFreeAb.shortExact U).2 hU_charts.pairRestrictBijective).mp
    hV.pairRestrictBijective

/-- The class on `p`-adic tests that `λ₁` gives on the symbol `[dT/T]`
(`New.Variety.hodgeTateMap_symbolClass`): the boundary class of the pair `(𝔸¹, 𝔸¹ ∖ 0)` times the
class of the extension `0 → T → Bˣ → Tˣ → 0` of `New.Variety.thickeningOver.shortExact_oneSubMu`,
pulled back along `New.Variety.Gm.ofCoord`. -/
def unitsExtClass :
    H (genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))) genericCoeff 2 :=
  ((relFreeAb.shortExact (unimodular (k := k) (d := 1))).2.map_of_exact
      (restrictAlong genericOver)).extClass.comp
    (H.map _ (genericOver.whiskerLeft Gm.ofCoord) 1 shortExact_oneSubMu.2.extClass) rfl

/-- Let `(j, y, ω)` cancel `New.Variety.unitsExtClass` in the sense of
`New.Variety.IsTodaCancellation`, for the gluing of the two perfect discs, where `ε` sends the point
to a unit for the multiplication of `R[1/p]` (`h_unit`). If the pull-back of `unitsExtClass` along
`j` is the pull-back of `η` along `j'` (`h_pull`), then for `N` with flat values and `x` in
`H^n(N, R[1/p])`, the product `x × η` vanishes only if `x = 0`. -/
lemma eq_zero_of_cup_eq_zero_of_isTodaCancellation {B K : AbFunctor PadicTest}
    {q : freeAb twoDiscs ⟶ genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))}
    {ε : freeAb (onePointFunctor PadicTest) ⟶ genericCoeff}
    {j : B ⟶ genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))}
    {y : freeAb (onePointFunctor PadicTest) ⟶ K} {ω : TotalH B K}
    (h_toda : IsTodaCancellation gluing (oneSub (discTwist epsPow)) q unitsExtClass ε j y ω)
    (h_unit :
      tensorPoint ε genericCoeff ≫
          (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing =
        𝟙 genericCoeff)
    {η : H (genericOver ⋙ freeAb.obj (projSpace k 1)) genericCoeff 2}
    {j' : B ⟶ genericOver ⋙ freeAb.obj (projSpace k 1)}
    (h_pull : H.map genericCoeff j 2 unitsExtClass = H.map genericCoeff j' 2 η)
    {N : AbFunctor PadicTest} [HasFlatValues N] {n : ℕ} (x : H N genericCoeff n)
    (hx : cup (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing x η (add_comm 2 n) =
      0) :
    x = 0 := by
  -- Apply `h_toda` to `Φ = N ⊗ -` and `m`, the class `x ⊗ genericCoeff` followed by multiplication:
  -- its product with `j^* unitsExtClass` is the pull-back along `j'` of `x × η = 0`.
  let Φ : AbFunctor PadicTest ⥤ AbFunctor PadicTest := abTensor N
  let mult : abTensor genericCoeff genericCoeff ⟶ genericCoeff :=
    (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing
  let m : TotalH (Φ genericCoeff) genericCoeff :=
    TotalH.comp (TotalH.map (abTensor.flip genericCoeff) x.toTotalH) (.homClass mult)
  have h_zero :
      pullbackAlong (Φ.map j) (TotalH.comp (TotalH.map Φ unitsExtClass.toTotalH) m) = 0 :=
    calc
      _ = TotalH.comp (TotalH.map Φ (pullbackAlong j unitsExtClass.toTotalH)) m := by
        rw [TotalH.map_comp_assoc, map_homClass]
      _ = TotalH.comp (TotalH.map Φ (pullbackAlong j' η.toTotalH)) m := by
        rw [Abelian.Ext.toTotalH, Abelian.Ext.toTotalH, pullbackAlong_of, pullbackAlong_of, h_pull]
      _ = pullbackAlong (Φ.map j') (TotalH.comp (TotalH.map Φ η.toTotalH) m) := by
        rw [TotalH.map_comp_assoc, map_homClass]
      _ = pullbackAlong (Φ.map j') (cup mult x η (add_comm 2 n)).toTotalH :=
        congrArg _ ((comp_assoc_of_eq rfl _).trans (cup_of ..))
      _ = 0 := by
        rw [hx]
        exact (congrArg _ (map_zero _)).trans (map_zero _)
  -- Pulling `m` back along `S ↦ S ⊗ ε` recovers `x`, and by `h_toda` this pull-back is zero;
  -- `subsingleton_H_cokernel_gluing` gives the acyclicity of the cokernel of the gluing that it
  -- needs.
  have h_vanish : pullbackAlong (tensorPoint ε N) m = 0 :=
    (h_toda.pullbackAlong_comp_map_eq Φ (subsingleton_H_cokernel_gluing isCohomEquiv_gluing_generic
      N)
      (tensorPoint (𝟙 _) _) m 0 (h_zero.trans (map_zero _).symm)).trans (map_zero _)
  rw [pullbackAlong_tensorPoint_comp_eq_self x.toTotalH h_unit] at h_vanish
  exact DirectSum.of_injective n (h_vanish.trans (map_zero _).symm)

end New.Variety

end LinePointClass

/-! ## Point classes of projective space -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.LinearIndependence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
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

/-- Points on one component have one class. Let `g` be the coordinates of a point `η` over a
field, `k` algebraically closed. Let `z₀` be a `k`-point with coordinates `v₀` on the cone of `g`,
and `y` a `k`-point whose image over a non-zero `k`-algebra `K` has coordinates `v` on that cone.
Then `y` and `z₀` have the same class, since global functions are constant on the cone. -/
lemma New.Variety.pointClass_eq_of_isHomogeneousSolution {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k]
    {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ}
    [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {F : Type} [Field F] [Algebra k F] {η : PointsIn Y (of k F)}
    {g : ι → F} (hg : IsCoordsWithUnit L η g) {z₀ : PointsIn Y (of k k)} {v₀ : ι → k}
    (hz₀ : IsCoordsWithUnit L z₀ v₀) (hv₀ : CutsOutLocus.IsHomogeneousSolution k g v₀)
    {K : CommAlg k} [Nontrivial K] {y : PointsIn Y (of k k)} {v : ι → K}
    (hy : IsCoordsWithUnit L ((algPointsOf k R Y).map structureMap y) v)
    (hv : CutsOutLocus.IsHomogeneousSolution k g v) :
    pointClass (X := algPointsOf k R Y) d y = pointClass (X := algPointsOf k R Y) d z₀ := by
  refine pointClass_eq_of_functions_eq fun f ↦ ?_
  obtain ⟨a, h_const⟩ :
      ∃ a : k, ∀ {A : CommAlg k} [Nontrivial A] {x : PointsIn Y A} {v : ι → A},
        IsCoordsWithUnit L x v →
        CutsOutLocus.IsHomogeneousSolution k g v → (f.app A x).down 0 = algebraMap k A a :=
    hg.exists_app_eq_algebraMap_of_isHomogeneousSolution f
  rw [h_const hz₀ hv₀]
  -- At the image of `y` in `K`, the function takes the image in `K` of its value at `y`.
  have h_y : (structureMap (A := K)).hom' ((f.app (of k k) y).down 0) =
      (structureMap (A := K)).hom' (algebraMap k k a) := by
    simpa using! h_const hy hv
  exact (structureMap (A := K)).hom'.injective h_y

/-- A point `x` with coordinates `v` on the cone of `g`, the coordinates of a field point `η`,
avoids the `k`-points of `T` whose class differs from that of `z₀`, if `z₀` has coordinates `v₀` on
that cone: no value of `x` in a field comes from such a point. -/
lemma New.Variety.mem_offPoints_of_isHomogeneousSolution {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k] {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)}
    {d : ℕ} [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {F : Type} [Field F] [Algebra k F] {η : PointsIn Y (of k F)}
    {g : ι → F} (hg : IsCoordsWithUnit L η g) {z₀ : PointsIn Y (of k k)} {v₀ : ι → k}
    (hz₀ : IsCoordsWithUnit L z₀ v₀) (hv₀ : CutsOutLocus.IsHomogeneousSolution k g v₀)
    {A : CommAlg k} {x : PointsIn Y A} {v : ι → A} (hx : IsCoordsWithUnit L x v)
    (hv : CutsOutLocus.IsHomogeneousSolution k g v) (T : Set (PointsIn Y (of k k))) :
    x ∈ (offPoints (T \ pointClass d ⁻¹' {pointClass d z₀})).obj A := by
  rintro K φ hK ⟨y, ⟨-, hy_class⟩, hxy⟩
  let h_field : Field K := hK.toField
  have hy_coords : IsCoordsWithUnit L ((algPointsOf k R Y).map structureMap y) (φ ∘ v) := by
    rw [← hxy]
    exact hx.comp φ
  exact hy_class (pointClass_eq_of_isHomogeneousSolution hg hz₀ hv₀ hy_coords (hv.map φ.hom'))

/-- Pull-back along a map `u` injective on points sends the class of `x` to the sum of the classes
of the points of `s`, if `u` sends the points of `s` to `x` and every field point over `x` comes
from a point of `s`. -/
lemma New.Variety.map_pointClass_eq_sum_of_injective {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (x : X.obj (of k k)) (u : W ⟶ X) (hu : ∀ A : CommAlg k, Function.Injective (u.app A))
    (s : Finset (W.obj (of k k))) (hs_mem : ∀ y ∈ s, u.app (of k k) y = (constMap x).app (of k k) y)
    (hs_all : ∀ K : CommAlg k, IsField K → ∀ y : W.obj K,
      u.app K y = (constMap x).app K y → ∃ y₀ ∈ s, y = W.map structureMap y₀) :
    HodgeH.map (freeAb.map u) (pointClass d x) = ∑ y ∈ s, pointClass d y := by
  -- The fibres of `u` are reduced, as `u` is injective on `k[ε]`-points.
  refine map_pointClass_eq_sum x u s ⟨fun y h_coin ↦ hu _ ?_, hs_mem, hs_all⟩
  rw [u.naturality_apply, h_coin]
  exact (map_map_structureMap _ x).symm

/-- Pull-back along a map `u` that is injective on points sends the class of the image `u y` of a
`k`-point `y` to the class of `y`. -/
lemma New.Variety.map_pointClass_app_of_injective {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (u : W ⟶ X) (hu : ∀ A : CommAlg k, Function.Injective (u.app A)) (y : W.obj (of k k)) :
    HodgeH.map (freeAb.map u) (pointClass d (u.app (of k k) y)) = pointClass d y := by
  have h_fibre : ∀ K : CommAlg k, IsField K → ∀ y' : W.obj K,
      u.app K y' = (constMap (u.app (of k k) y)).app K y' →
      ∃ y₀ ∈ ({y} : Finset (W.obj (of k k))), y' = W.map structureMap y₀ := by
    intro K hK y' hy'
    refine ⟨y, Finset.mem_singleton_self y, hu K ?_⟩
    rw [hy', u.naturality_apply]
    rfl
  rw [map_pointClass_eq_sum_of_injective _ u hu {y} (by simp [constMap]) h_fibre, sum_singleton]

/-- Pull-back along a map `u` that is injective on points kills the class of a `k`-point `z` over
which `u` has no field point. -/
lemma New.Variety.map_pointClass_eq_zero_of_injective {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (u : W ⟶ X) (hu : ∀ A : CommAlg k, Function.Injective (u.app A)) (z : X.obj (of k k))
    (h_none : ∀ K : CommAlg k, IsField K → ∀ y : W.obj K, u.app K y ≠ (constMap z).app K y) :
    HodgeH.map (freeAb.map u) (pointClass d z) = 0 := by
  simpa using map_pointClass_eq_sum_of_injective z u hu ∅ (by simp)
    fun K hK y hy ↦ absurd hy (h_none K hK y)
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.Kolyvagin.DerivativeCocycles
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Representation end GRHReadable.Representation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kolyvagin's derivative cocycles from Gauss sums, for one set of primes

The main result, `New.OddPart.exists_isKolyvaginSystem`, constructs Kolyvagin's cocycles `κ S` with
values in `O/lⁿ` from the Jacobi-type quotients `J` of `New.OddPart.exists_isJacobiFamily`. One
takes `lⁿ`-th roots `y` of `J`, forms the roots of unity `γ y / (g γ g⁻¹) y`, applies the derivative
operators at the primes of `S` and sums against `aᵉ ψ(a)`. The local properties are read modulo a
place, where roots of unity of order prime to it stay distinct.

* `New.OddPart.IsKolyvaginSystem`: the properties of the cocycles `κ S`.
* `New.OddPart.exists_isKolyvaginSystem`: a Kolyvagin system exists.
* `New.OddPart.derivativeSum`: the derivative operators followed by the character sum.

Conventions: `Ω = ℚ̄` is an algebraic closure of `ℚ`, and its places are valuation subrings
(`ClosurePlace`); `DiscreteUnits Ω` is `Ω^×` written additively, so `n • u` is `uⁿ`, and
`galUnitsRep g` is the action of `g` on it; `New.QZ.ofZMod M a` is `a/M` in `ℚ/ℤ`;
`QuotSpan (l ^ n : O)` is `O/lⁿ`; `floorDiff c x` is `⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`, where `⟨x⟩` is the
representative of `x` in `[0, 1)`.

Notions from other files:
* `New.OddPart.principalUnits B`: the units of `Ω` congruent to `1` modulo the maximal ideal of `B`,
  as an additive subgroup of `DiscreteUnits Ω`.
* `New.IsFrob B q σ`: `σ` stabilises `B`, and `σ x ≡ x ^ q` modulo the maximal ideal of `B` for
  every `x` in `B`; for `q = 1` this says that `σ` lies in the inertia group of `B`.
* `New.rootPowHom Ω m`: the map `ℤ/m → Ω^×`, `t ↦ ζᵗ`, for a fixed primitive `m`-th root of unity
  `ζ`; it is injective, and its image is the set of `m`-th roots of unity.
* `New.cyclotomicPowDirichlet l e ψ`: the character `cycᵉ ψ` of `Gal(ℚ̄/ℚ)` with values in `Oˣ`,
  where `cyc` is the `l`-adic cyclotomic character.

## Relation to the literature

Known result: Kolyvagin's derivative classes of the Euler system of Gauss sums. Here the classes
carry a Tate twist and a Dirichlet character and are cocycles over the rationals that vanish at one
fixed element. Their ramification, the relation between Frobenius and inertia, and the link between
the bottom class and the Stickelberger element are also covered. Source: K. Rubin, Kolyvagin's
system of Gauss sums, Arithmetic Algebraic Geometry (Texel 1989), Progr. Math. 89, 1991, 309-324;
with a Tate twist: G. Banaszak, W. Gajda, Euler systems for higher K-theory of number fields, J.
Number Theory 58 (1996).
-/

namespace New.OddPart

open _root_.GRHReadable.New.QZ _root_.GRHReadable.Finset _root_.Finset _root_.MulAut _root_.GRHReadable.Function _root_.Function _root_.ZMod _root_.NeZero _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Representation _root_.Representation _root_.Multiplicative _root_.GRHReadable.New.Selmer

section

variable {O : Type} [CommRing O] {B : ClosurePlace} {g : Gal(Ω/ℚ)} {u : DiscreteUnits Ω}
  {m a M N l n e : ℕ} [NeZero m] [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  {ψ : DirichletCharacter O N} [Algebra (ZMod (l ^ n)) (QuotSpan (l ^ n : O))]
  {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n))}
  {S : Finset Nat.Primes} {d f : Nat.Primes → ZMod (l ^ n)} {G G' : QZ → ZMod (l ^ n)}
  {γ : Gal(Ω/ℚ)} {q : Nat.Primes} {τ φ : Gal(Ω/ℚ)} {Y : ZMod q → DiscreteUnits Ω}
  {y : DiscreteUnits Ω} {v : (ZMod q)ˣ} {lg : (ZMod q)ˣ → ℤ}

lemma val_toMul_galUnitsRep : ((galUnitsRep g u).toMul : Ω) = g • (u.toMul : Ω) :=
  rfl

end

end New.OddPart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.GaloisWeight
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleCarrierBaseAlgCarrierObjHodgeTestAddCommGrpCatHodgeCoeff _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Variety.HodgeTatePair end GRHReadable.New.Variety.HodgeTatePair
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

/-! ## Galois action in weight h -/

section GaloisWeight

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.HodgeTatePair

variable {p : ℕ} {k E : Type} [Field k] [EmbeddedInQpBar p k] {g : Gp p} [Field E] [Algebra E k]

/-- Let `g` in `Gal(ℚ̄_p/ℚ_p)` fix the subfield `E` of `k ⊆ ℚ̄_p`. Let `x` be a Hodge class of `N`
over `E`, meaning a degree-`q` Ext class from `(A, M) ↦ N(A ⊕ M)` to `(A, M) ↦ ⋀_A M`. Let `ξ` be a
degree-`n` class on `p`-adic tests `S` (families of valuation rings over O_C) with coefficients
`S[1/p]`, such that `hodgeTateMap h x.baseChange = restrictToPairs ξ`. Here `hodgeTateMap h` uses
the `h`-th power of the contraction class, and `restrictToPairs` is the restriction from tests to
pairs of a test and a free module. Let `t : k` map to the value of the cyclotomic character at
`g⁻¹`. Let `τ` be the identity of each ring `S[1/p]`, viewed as an `E`-algebra map from the ring of
`S` to that of its twist by `g`. Then the pull-back of `ξ` along the twist by `g`, `τ` and the
identification `twistGenericCoeff g` of the coefficients has the same image under `restrictToPairs`
as `t ^ h • ξ`. -/
theorem hodgeTateMap_galois_twist
    (hg : ∀ z : E, g (algebraMap k (PadicAlgCl p) (algebraMap E k z)) =
      algebraMap k (PadicAlgCl p) (algebraMap E k z))
    {N : AbFunctor (CommAlg E)} {q h n : ℕ} {x : HodgeH N q} {t : k}
    {ξ : H (genericOver ⋙ restrictAlg E k ⋙ N) genericCoeff n}
    (hξ : hodgeTateMap h x.baseChange = restrictToPairs ξ)
    (ht : algebraMap k (PadicAlgCl p) t = algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicGp g⁻¹).val) :
    let τ : genericOver ⋙ restrictAlg E k ⟶ PadicTest.twist g ⋙ genericOver ⋙ restrictAlg E k :=
      .mk fun (c : PadicTest) ↦
      CommAlg.homOfRingHom (.id c.GenericRing) fun (z : E) ↦ by
        symm
        erw [c.genericStructureMap_twist, smul_coe_Cp, hg]
        rfl
    restrictToPairs
        ((Comparison.of (PadicTest.twist g) (twistGenericCoeff g)).pull (whiskerRight τ N) n ξ :
        H (genericOver ⋙ restrictAlg E k ⋙ N) genericCoeff n) =
      restrictToPairs (t ^ h • ξ) := by
  -- The twist by `g`, combined with scaling the module of a pair by `t`, gives a map `T` over `E`
  -- from `pairAlg` to its twist. The claim is then a computation of Yoneda products: twisting moves
  -- past `contractionPow h` (`contractionPow_galTwist`) and turns into the scaling
  -- `HodgeTest.scaleModule t` (`pull_twist`).
  intro τ
  let φ : HodgeTest k ⥤ HodgeTest E := (HodgeTest.baseComparison (k := k) (E := E)).functor
  let σ : toHodgeTest ⋙ φ ⟶ galTwist g ⋙ toHodgeTest ⋙ φ :=
    toHodgeTest.whiskerLeft (HodgeTest.scaleModule t φ) ≫ .mk fun X ↦ ⟨τ X.test, .id⟩
  let B : HodgeTatePair ⥤ CommAlg E := (toHodgeTest ⋙ φ) ⋙ HodgeTest.sqZeroExt
  let S : B ⟶ galTwist g ⋙ B := whiskerRight σ HodgeTest.sqZeroExt
  -- The components of `T`: the identity on `thickeningOver` and `S` on the square-zero extension.
  -- They are `E`-linear because `g` fixes `E`.
  let A : HodgeTatePair ⥤ CommAlg E := pairAlg ⋙ restrictAlg E k
  let T₀ (X : HodgeTatePair) : A.obj X ⟶ (galTwist g ⋙ A).obj X := CommAlg.homOfRingHom
    ((RingHom.prodMap (.id _) (S X).hom.toRingHom).restrict _ _ (by tauto)) fun z ↦
      Subtype.ext (Prod.ext ((congrArg _ (hg z).symm).trans (DFunLike.congr_fun
        (PadicTest.uniqueLift_comp_eq_uniqueLift_twist g X.test) _)) ((S X).hom.commutes' z))
  have h_nat (X Y : HodgeTatePair) (f : X ⟶ Y) :
      A.map f ≫ T₀ Y = T₀ X ≫ (galTwist g ⋙ A).map f := by
    -- The factor `t` from `HodgeTest.scaleModule` is the factor `cyclotomicGp g⁻¹` by which the
    -- twist changes `mulMu` (`thickeningOver.mulMu_twist`).
    have h_scal (m : Fin X.rank → X.GenericRing) :
        Y.test.genericStructureMap (algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicGp g⁻¹).val) *
          (show Y.test.GenericRing from (f.snd m).1) = (f.snd (t • m)).1 := by
      rw [← ht, ← algebraMap_smul X.GenericRing, map_smulₛₗ, RingHom.coe_coe, AlgHom.commutes]
      rfl
    -- first component: `mulMu` and `h_scal`; second component: `S` is natural
    ext z
    refine Subtype.ext (Prod.ext ?_ (ConcreteCategory.congr_hom (S.naturality f) _))
    exact congrArg (_ + ·) ((thickeningOver.mulMu_twist g Y.test _).trans (congrArg _ (h_scal _)))
  -- Only the second component of `T` is used below.
  obtain ⟨T, hT⟩ : ∃ T : A ⟶ galTwist g ⋙ A,
      ∀ (X : HodgeTatePair) (x : A.obj X), (T X x).val.snd = S X x.val.snd :=
    ⟨⟨T₀, h_nat⟩, fun _ _ ↦ rfl⟩
  let y : H (A ⋙ N) (toHodgeTest ⋙ hodgeCoeff) q :=
    (Comparison.restrict toHodgeTest _).pull (whiskerRight toSqZero (restrictAlg E k ⋙ N)) q
      x.baseChange
  let α : TotalH (A ⋙ N) (galTwist g ⋙ A ⋙ N) := homClass (whiskerRight T N)
  let β : TotalH (galTwist g ⋙ scalarCoeff) scalarCoeff :=
    homClass (toTest.whiskerLeft (twistGenericCoeff g))
  let u : TotalH (galTwist g ⋙ formCoeff) scalarCoeff :=
    TotalH.comp (TotalH.map (restrictAlong (galTwist g)) (contractionPow h)) β
  let s : formCoeff ⟶ formCoeff := toHodgeTest.whiskerLeft (HodgeTest.scaleModule t hodgeCoeff)

  have h_tw : pullbackAlong (twistForms g) u = contractionPow h := contractionPow_galTwist g h
  -- The class `y` comes from the Hodge class `x` over `E`, so its twist along `T` is its scaling
  -- by `t`.
  have h_pull : TotalH.comp α (TotalH.map (restrictAlong (galTwist g)) y.toTotalH) =
      TotalH.comp y.toTotalH (homClass (s ≫ twistForms g)) := by
    refine pull_twist (Comparison.pull_trans _) σ (whiskerRight T N) (by ext; rfl) ?_
    ext : 2
    -- `using!`: the goal carries identity whiskerings `toHodgeTest.whiskerLeft (𝟙 _)` that `simp`
    -- does not remove; they unfold to `𝟙`
    simpa using! (N.map_commSq ⟨by ext; apply hT⟩).w
  -- Here `restrictToPairs ξ = TotalH.comp y.toTotalH (contractionPow h)` by `hξ`.
  calc
    _ = TotalH.comp α
        (TotalH.comp (TotalH.map (restrictAlong (galTwist g)) (restrictToPairs ξ)) β) := by
      -- `erw`: after unfolding `restrictToPairs`, the classes live over `(restrictAlong F).obj G`
      -- on one side and `F ⋙ G` on the other, which agree only up to unfolding
      erw [map_of, of_comp_homClass, pullbackAlong_of]
      simp [restrictToPairs, Comparison.pull, H.map, H.push, mapExactFunctor_mapExactFunctor,
        mapExtAddHom, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
      congr 3 with : 2
      exact (N.map_commSq ⟨by ext; apply congrArg TrivSqZeroExt.fst (hT ..)⟩).w.symm
    _ = TotalH.comp α (TotalH.comp (TotalH.map (restrictAlong (galTwist g)) y.toTotalH) u) := by
      rw [← hξ]
      exact congrArg _ (TotalH.map_comp_assoc ..)
    _ = TotalH.comp y.toTotalH (pullbackAlong (s ≫ twistForms g) u) := comp_assoc_of_sq h_pull _
    _ = TotalH.comp y.toTotalH (pullbackAlong s (contractionPow h)) := by
      rw [← pullbackAlong_pullbackAlong, h_tw]
    _ = restrictToPairs (t ^ h • ξ) := by
      -- scaling the module by `t` multiplies `contractionPow h` by `t ^ h`
      rw [restrictToPairs.map_smul, ← hξ, scaleModule_comp_contractionPow, comp_smul]
      rfl

end GaloisWeight

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.BallModel
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

/-!
## The ball chart of moduli points with a given frame

A point `New.Variety.ModuliPoint` is a triple (x, ℓ, P): an adelic frame x, a line in ℂⁿ, recorded
as the reflection ℓ that fixes it, and vectors P_i in (E ⊗ ℝ)ⁿ. For fixed x the frame determines a
form β, and the lines that occur are those positive for H = Φ_{v₀}(β); they form a ball in ℂ^(n−1).
-/

section BallModel

open _root_.Topology _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.ComplexOrder _root_.Complex _root_.LinearMap _root_.Real _root_.Fintype _root_.GRHReadable.Finset _root_.Finset

namespace New.Variety

section PeriodsOnTheBall

variable (E : Type)
  {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n] [DecidableEq n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) (H : Matrix n n ℂ)

/-- The set of b in ℂ^(n−1) such that x = e⁻¹(1, b) in ℂⁿ is positive for H, that is, Re ∑ x_i
H_ij conj(x_j) > 0. -/
abbrev positiveBall : Set (BallBase n) :=
  {b : BallBase n | 0 < (e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b))).re}

/-- The matrix of w ↦ 2(uᴴHw)/(uᴴHu)·u − w; if uᴴHu ≠ 0 it fixes u and is −1 on the w with
uᴴHw = 0. -/
abbrev formReflection (u : n → ℂ) : Matrix n n ℂ :=
  vecMulVec u ((2 / star u ⬝ᵥ H *ᵥ u) • star u ᵥ* H) - 1

end PeriodsOnTheBall

variable {E : Type} {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) {H : Matrix n n ℂ}

/-- An analytic family f around the point o, with A p = `f.ballPoint o.markedPoint p` its point at p
with the vectors of o: A 0 = o, f meets every point with the frame of o, and an isomorphism from a
translate of o to o acts linearly on the parameters near 0, with a determinant formula for its local
term. -/
structure IsBallFamily {ν : ℕ} (o : ModuliPoint E D.Index ν) (f : AnalyticFamily D) : Prop where
  /-- The domain of the family contains the parameter `0`. -/
  zero_mem : 0 ∈ f.domain
  /-- At `0` the family passes through `o`. -/
  ballPoint_zero : f.ballPoint o.markedPoint 0 = o
  /-- Each point with the frame of `o` is the point of `f` at some p with p.1 ∈ f.domain and vectors
  0. -/
  exists_ballPoint_eq (a : ModuliPoint E D.Index ν) (ha : a.frame = o.frame) :
    ∃ p ∈ f.domain.carrier ×ˢ .univ, f.ballPoint 0 p = a
  /-- If z : o·(g, α) ≅ o at level `levelGU D.Index D.level` has separable characteristic polynomial
  and the reflection of o is `markedReflection z j`, some linear map K has z : A(q)·(g, α) ≅ A(Kq)
  for q near 0, where A(q) = `f.ballPoint o.markedPoint q`, and p(t) = p(0)·det(1 − tK) for
  p = `localTerm α z.val.charpoly j`. -/
  exists_linear_isLevelIso {g : GUPlus E D.Index} {α : Fin ν → NumberField.RingOfIntegers E}
    {z : GL D.Index E} {j : D.Index} (hz : z.val.charpoly.Separable)
    (h_refl : o.reflection = markedReflection z j)
    (h_iso : (o.act g α).IsLevelIso (levelGU D.Index D.level) z o) :
    ∃ K : Module.End ℂ (BallBase D.Index × (Fin ν → BallFibre E D.Index)),
      (∀ᶠ q in 𝓝 0, ((f.ballPoint o.markedPoint q).act g α).IsLevelIso (levelGU D.Index D.level) z
        (f.ballPoint o.markedPoint (K q))) ∧
      ∀ t : ℂ, (localTerm α z.val.charpoly j).eval t = (localTerm α z.val.charpoly j).eval 0 *
        (1 - t • K).det

end New.Variety

end BallModel

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.FamilyFromPoints
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.AddObj end GRHReadable.New.AddObj
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
namespace GRHReadable.New.ThetaTori.ThetaTorus end GRHReadable.New.ThetaTori.ThetaTorus
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Linear systems and theta families from dense complex points carrying theta tori

This file builds objects from their values at a dense family of complex points. A linear system is a
line bundle whose transition functions are the ratios `s j / s i`, that is, a map to projective
space. `New.Variety.ThetaNull.exists_isLinearSystem` extends coordinates given at a dense family `ξ`
of complex points of a reduced scheme (`New.IsSeparatingFamily`) to a linear system. It needs a
linear system `M` with homogeneous coordinates `m a` at each `ξ a`. It also needs each of `w`, `m`
to be locally a regular function times sums of the other. The result has the Picard class of `M`.
The second part builds a family of theta-embedded abelian schemes `New.ThetaFamily D` over a base
`S` from complex points `η k` of `S` that carry theta tori `x k`. The scheme `A` is the closure of
the theta points. The group law, the action and all identities extend from these points by density,
using Riemann's relation for theta functions.

## Main definitions and results

* `New.exists_isAbelianScheme`: group and module axioms pass from dense families of vector spaces to
  `A`.
* `New.Variety.exists_maps_of_riemann_relation`: the extension step along Riemann's relation.
* `New.Variety.exists_add_and_intAction`: the addition and the action of `𝓞 E` extend to `A`.
* `New.Variety.exists_isThetaStructure`: the theta law on base changes to local rings.
* `New.Variety.exists_thetaFamily_of_points`: the family exists, modelled on `x i` at each `η i`.
  The remaining lemmas of the second part are steps of its proof.

Notions from other files:
* `New.LineBundle.IsHomogeneousCoords`: a vector `v` gives homogeneous coordinates of a point `t`
  for a line bundle: `v j` is a unit exactly when `t` lands in chart `j`, and there the transitions
  from chart `j` are the ratios `v k / v j`.
* `New.LineBundle.IsLinearSystem`: a line bundle whose transitions are regular on their charts,
  vanish off them, and are homogeneous coordinates of every point of the chart.
* `New.PointFn.IsRegularOn`: a function `f` is regular on an open `U`: at points `t : Spec A → X`
  that land in `U`, its value commutes with all ring maps `φ : A → B`.
* `New.Variety.AllSpecializeTo S Q`: every point of `S` specialises to the image of a point over an
  algebraically closed field with the property `Q`.
* `New.ThetaTori.ThetaTorus.IsRiemannTuple`: coefficient tuples for Riemann's relation.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

/-! ## Linear systems from coordinates at dense points -/

/-!
## Theta families from dense complex points carrying theta tori

Smoothness and the group axioms by density, the level coordinates of a theta torus, padding tuples,
and the extension of the group law and of the theta structure from the points `η i` to `A`.
-/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.NumberField _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn _root_.GRHReadable.New.AddObj _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Variety.ThetaNull _root_.AlgebraicGeometry.Scheme _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.ThetaTori.ThetaTorus _root_.GRHReadable.New.ThetaTori.PeriodMap _root_.CategoryTheory.Category _root_.CategoryTheory.Over _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.IsLocalRing

attribute [local instance low] Fintype.ofFinite

variable {V ι κ : Type} [FinComplexSpace V] {S : Scheme} [IsReduced S] [IsLocallyNoetherian S]
  [Finite ι] {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}

section LevelCoordinates

variable {E : Type} [Field E] [CMBase E] {D : PEL E}

/-- The fibre of the theta family `X` at the complex point `t` is modelled on the theta torus `x`:
it has a torus model (a uniformisation by `V` along `t` with theta coordinates) for the period map
of `x`, whose theta coordinates are the theta functions of `x`. -/
def ThetaFamily.IsModelledOn {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 E))}
    (X : ThetaFamily D S τ) (t : Spec (CommRingCat.of ℂ) ⟶ S) {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) : Prop :=
  ∃ m : TorusModel (X := X) t x.toPeriodMap, m.θ = fun z k ↦ x.thetaCoord k z

end LevelCoordinates

end New
end GRHReadable
end


