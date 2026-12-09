-- Prove2me | Definitions.hex_20.hex_40.Def_GRHReadableT020
-- name    : GRHReadableT020
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:24:03.106481+00:00
-- url     : https://prove2.me/theorems/2040f1a2-bb94-5b77-a7c0-681b25babbba
-- title:
--   Definitions bundle GRHReadableT020 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 109 declarations of that development: 19 definitions, 5 inductive types or structures, 5 instances and 80 theorems. The definitions and types are `GRHReadable.New.Variety.ContinuousUpTo`, `GRHReadable.New.Variety.HasPartitions`, `GRHReadable.New.Variety.IsAcyclicAt`, `GRHReadable.New.Variety.IsLineChartCase`, `GRHReadable.New.Variety.IsMayerVietorisExact`, `GRHReadable.New.Variety.IsZeroLocusFamily`, `GRHReadable.New.Variety.ResiduePlace.ValuativeLift`, `GRHReadable.New.Variety.ResiduePlace.finiteValueSubring`, `GRHReadable.New.Variety.ResiduePlace.killingPlaces`, `GRHReadable.New.Variety.ResiduePlace.placeGraph`, `GRHReadable.New.Variety.ResiduePlace.placeSpace`, `GRHReadable.New.Variety.ResiduePlace.placeSpaceMap`, `GRHReadable.New.Variety.ResiduePlace.placesFiniteOn`, `GRHReadable.New.Variety.absIntegrallyClosedSubrings`, `GRHReadable.New.Variety.absIntegrallyClosedSubrings.IsSplitting`, `GRHReadable.New.Variety.absIntegrallyClosedSubrings.extendedIdeal`, `GRHReadable.New.Variety.absIntegrallyClosedSubrings.quotientFunctor`, `GRHReadable.New.Variety.absIntegrallyClosedSubrings.toRingHom`, `GRHReadable.New.Variety.baseChangeFunctor`, `GRHReadable.New.Variety.cohomologyFunctor`, `GRHReadable.New.Variety.integralClosureAdjoin`, `GRHReadable.New.Variety.onTests`, `GRHReadable.New.Variety.pullbackOver`, `GRHReadable.New.Variety.truncMap`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Etale.Basic`, `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Etale.DenseSubfunctors`, `Lib.Cohomology.Etale.FilteredLimits`, `Lib.Cohomology.Etale.ProperFunctors`, `Lib.Cohomology.Etale.RelativeChains`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.Cohomology.LerayHirsch`, `Lib.Cohomology.ProperBaseChange.LineCharts`, `Lib.Cohomology.ProperBaseChange.PlaceSpace`, `Lib.Cohomology.ProperBaseChange.SubringSplitting`, `Lib.Cohomology.TorsionTheories`, `Lib.General.Algebra.CohomologyBaseChange`, `Lib.General.Geometry.PointsOfProperSchemes`, `Lib.PadicComparison.Descent.TestCategory`.
--
--   **Imports.** It imports the bundles `GRHReadableT005`, `GRHReadableT007`, `GRHReadableT008`, `GRHReadableT009`, `GRHReadableT010`, `GRHReadableT011` and `GRHReadableT012` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT028`, `GRHReadableT029`, `GRHReadableT030` and `GRHReadableT031`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_7f.hex_8c.Def_GRHReadableT005
import Definitions.hex_50.hex_47.Def_GRHReadableT007
import Definitions.hex_8a.hex_89.Def_GRHReadableT008
import Definitions.hex_58.hex_ea.Def_GRHReadableT009
import Definitions.hex_e9.hex_bc.Def_GRHReadableT010
import Definitions.hex_45.hex_22.Def_GRHReadableT011
import Definitions.hex_e3.hex_b5.Def_GRHReadableT012

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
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

section Defs

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.AddCommGrpCat _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Function _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.FreeAbelianGroup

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

/-! ### Tests with rings: idempotents and Zariski descent -/

/-- The tests `C`, with rings `ι A`, can be cut along idempotents, compatibly with the coefficients
`F`: each idempotent e ≠ 1 of ι(A) has a `New.Variety.IsQuotientByElem` A → B, and
ι(A) ≅ ι(B₁) × ι(B₂) via maps A → B₁, B₂ implies F(A) ≅ F(B₁) × F(B₂). -/
structure HasPartitions where
  /-- Every idempotent `e ≠ 1` of the ring of `A` is killed by a universal map `π : A ⟶ B`, and the
  ring of `B` is the quotient by `e`. -/
  exists_quotient (A : C) (e : ι.obj A) :
      IsIdempotentElem e → e ≠ 1 → ∃ B π, IsQuotientByElem ι (B := B) e π
  /-- If two maps from `A` make the ring of `A` the product of the rings of `B₁` and `B₂`, they make
  the group `F.obj A` the product of `F.obj B₁` and `F.obj B₂`. -/
  bijective_prod {A B₁ B₂ : C} (π₁ : A ⟶ B₁) (π₂ : A ⟶ B₂) :
      Bijective (fun x : ι.obj A ↦ (ι.map (Y := B₁) π₁ x, ι.map (Y := B₂) π₂ x)) →
      Bijective fun x : F.obj A ↦ (F.map π₁ x, F.map π₂ x)

/-- If the subfunctor `U` of `Y` is locally everything for the rings `ι A`
(`New.Variety.IsZariskiLocallyTop`), then its restriction `U.whisker φ` along `φ : C' ⥤ C` is
locally everything for the rings `ι (φ A')`. -/
lemma IsZariskiLocallyTop.whisker {ι : C ⥤ CommRingCat} {U : Subfunctor Y}
    (h : IsZariskiLocallyTop ι U) : IsZariskiLocallyTop (φ ⋙ ι) (U.whisker φ) := by
  intro A y m hm_max
  obtain ⟨a, ha_not_mem, h_mem_of_unit⟩ : ∃ a ∉ m, ∀ (B : C) (f : φ.obj A ⟶ B),
      IsUnit (ι.map f a) → Y.map f y ∈ U B := h (φ.obj A) y m hm_max
  exact ⟨a, ha_not_mem, fun B f ↦ h_mem_of_unit (φ.obj B) (φ.map f)⟩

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

section TestRings

open _root_.IsLocalRing _root_.ValuationRing _root_.IsLocalization _root_.GRHReadable.New.Variety.IsAbsIntegrallyClosed _root_.LocallyConstant _root_.Ideal.Quotient

universe u

variable {A : Type u}
  {B : Type*} [CommRing A] [CommRing B]
  {M : Submonoid A} {f : A →+* B} (K : Type*) [Field K] [IsAlgClosed K]

/-! ### Products, localisations and quotients of test rings -/

/-- The quotient of a test ring by a radical ideal is a test ring. -/
lemma IsTest.quotient (h : IsTest A) {J : Ideal A} (hJ : J.IsRadical) : IsTest (A ⧸ J) := by
  have h_assoc (y : A ⧸ J) : ∃ x : A, Associated (Ideal.Quotient.mk J x) y :=
    (mk_surjective y).imp fun _ hx ↦ .of_eq hx
  exact ⟨h.of_surjective mk_surjective, (h.isComparableRing_of_associated h_assoc).id,
    J.isRadical_iff_quotient_reduced.mp hJ⟩

/-- The residue field of an absolutely integrally closed local domain is algebraically closed. -/
instance instIsAlgClosedResidueField_solutions [IsAbsIntegrallyClosedLocal A] : IsAlgClosed (ResidueField A) :=
  isAlgClosed (.of_surjective residue_surjective)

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

namespace Comparison

/-- For `η : φ ⟶ ψ` and `β : ψ ⋙ F ⟶ F'`, moving `η` from the coefficient map (`η F` before
`β`) to the source map (`η N` after `α`) does not change the comparison map. The target of `α` is
`φ ⋙ N`, written through the comparison `⟨φ, whiskerRight η F ≫ β⟩`. -/
lemma pull_whiskerRight {φ ψ : C' ⥤ C} (η : φ ⟶ ψ) (β : ψ ⋙ F ⟶ F')
    (α : N' ⟶ { functor := φ, coeffHom := whiskerRight η F ≫ β : Comparison F F' }.functor ⋙ N) :
    pull ⟨φ, whiskerRight η F ≫ β⟩ α n = pull ⟨ψ, β⟩ (α ≫ whiskerRight η N) n := by
  ext x
  -- `η` induces a map of restriction functors; push its naturality by `β` and pull it by `α`.
  have h_nat : push (φ ⋙ N) (whiskerRight η F) n (x.mapExactFunctor (restrictAlong φ)) =
      H.map (ψ ⋙ F) (whiskerRight η N) n (x.mapExactFunctor (restrictAlong ψ)) :=
    mapExactFunctor_naturality ((whiskeringLeft C' C Ab).map η) x
  change H.map F' α n (push (φ ⋙ N) (whiskerRight η F ≫ β) n
      (x.mapExactFunctor (restrictAlong φ))) =
    H.map F' (α ≫ whiskerRight η N) n (push (ψ ⋙ N) β n (x.mapExactFunctor (restrictAlong ψ)))
  rw [H.push_comp, h_nat, H.map_comp, ← H.map_push]

/-! ### Squares and composites of comparisons -/

end Comparison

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
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.Subgroup.FixesLeft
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

section BijectiveEquivalence

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.New.Variety.cech _root_.GRHReadable.New.Variety.fibreProd _root_.Fin

variable {C : Type _} [Category C] {Y E W V : C ⥤ Type 1} {p : E ⟶ Y} {u : W ⟶ Y} {q : V ⟶ W}
  {v : V ⟶ E}

attribute [local simp] _root_.GRHReadable.New.Variety.isPullback_iff
/-- The fibre power with `m + 2` factors is the pull-back of `p` along the fibre power with `m + 1`
factors, by the first coordinate `proj p (m + 1) 0` (`proj p m i` is the `i`-th coordinate map of
`cech p m` to `E`) and the map that drops the first coordinate: a tuple is its first coordinate
together with the remaining ones. -/
lemma isPullback_cech {m : ℕ} :
    IsPullback (Y := cech p m) (proj p (m + 1) 0)
      { app _ := ↾fun e ↦ ⟨fun j : Fin (m + 1) ↦ e.val j.succ, by grind⟩ } p (proj p m 0 ≫ p) := by
  -- The point over a tuple `a` and a point `x` is the tuple `a` with `x` put in front.
  refine isPullback_iff.mpr
    ⟨fun _ e ↦ e.property _ _, fun B a x (hx : p.app B x = p.app B (a.val 0)) ↦ ?_⟩
  -- the tuple `x, a 0, …, a m` lies in the fibre power, since all its entries lie over `p x`
  let b : Fin (m + 1 + 1) → E.obj B := cons x a.val
  have h_b : ∀ i j : Fin (m + 1 + 1), p.app B (b i) = p.app B (b j) := by
    simp [b, forall_fin_succ, hx, a.property _ 0]
  refine ⟨⟨b, h_b⟩, ⟨rfl, rfl⟩, ?_⟩
  -- it is the only one: a tuple is its first coordinate followed by the others
  rintro z ⟨rfl, rfl⟩
  exact Subtype.ext (cons_self_tail z.val).symm

end BijectiveEquivalence

/-! ## Bijective comparisons: representable case, fibres, universal points -/

section BijectiveComparisons

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.cech _root_.CategoryTheory.Arrow _root_.GRHReadable.New.Variety.BijectiveUpTo _root_.GRHReadable.New.Variety.sigma _root_.GRHReadable.New.Variety.IsPointwiseSurjective _root_.GRHReadable.New.Variety.fibreProd _root_.CategoryTheory.Iso

variable {C C' C'' : Type 1} [Category C] [Category C'] [Category C'']
  {F G N : AbFunctor C} {F' G' N' : AbFunctor C'} {F'' N'' : AbFunctor C''} {Y E : C ⥤ Type 1}
  {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} (c : Comparison F F') {A : C} {B : C'}
  (u : Y' ⟶ c.functor ⋙ reprBy A)

/-! ### Bijective comparisons and representable functors -/

/-- For a fully faithful functor `ψ : C ⥤ C'` and an object `c`, the functor
`d ↦ (ψ c ⟶ ψ d)` is represented by `c` through the identity of `ψ c`: the point map of the
identity is bijective at every object. -/
lemma pointMap_id_bijective_of_fullyFaithful (ψ : C ⥤ C') [ψ.Full] [ψ.Faithful] (c : C) :
    AllBijective fun d : C ↦
      pointMap (Y := ψ ⋙ reprBy (ψ.obj c)) (A := c) ⟨𝟙 (ψ.obj c)⟩ d := by
  intro d
  -- on `d` the map sends `f : c ⟶ d` to `𝟙 _ ≫ ψ.map f`
  have hψ : Bijective (ψ.map : (c ⟶ d) → _) := ⟨ψ.map_injective, ψ.map_surjective⟩
  exact ULift.map_bijective.mpr ((Iso.refl _).homFromEquiv.bijective.comp hψ)

namespace Comparison

attribute [instance] subsingleton_of_projective

end Comparison

end BijectiveComparisons

section ComparisonDescent

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.cech _root_.CategoryTheory.Arrow _root_.GRHReadable.New.Variety.BijectiveUpTo _root_.GRHReadable.New.Variety.sigma _root_.GRHReadable.New.Variety.IsPointwiseSurjective _root_.GRHReadable.New.Variety.fibreProd _root_.CategoryTheory.Iso

variable {C C' : Type 1} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'}
  {Y E : C ⥤ Type 1} {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} {c : Comparison F F'}
  {u : Y' ⟶ c.functor ⋙ Y} {v : E' ⟶ c.functor ⋙ E} {p : E ⟶ Y} {p' : E' ⟶ Y'}

namespace Comparison

/-! ### Descent: covers and fibres -/

/-! ### Universal points -/

/-- If `p` and `p'` are equivalences for `F` and `F'` and `v` lifts `u` along them
(`w : p' ≫ u = v ≫ p`), the comparisons along `u` and along `v` satisfy the same conditions of
`New.Variety.BijectiveUpTo`. -/
lemma bijectiveUpTo_congr (w : p' ≫ u = v ≫ c.functor.whiskerLeft p)
    (hp_equiv : IsCohomEquiv F (freeAb.map p)) (hp'_equiv : IsCohomEquiv F' (freeAb.map p')) :
    BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap u) n) r ↔
      BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap v) n) r :=
  BijectiveUpTo.congr hp_equiv hp'_equiv (map_pull_eq_pull_map (freeAb.map_commSq ⟨w⟩).w)

/-- If `p` and `p'` are equivalences for `F` and `F'` and `v` lifts `u` along them
(`w : p' ≫ u = v ≫ p`), the comparison is bijective along `u` if and only if it is along `v`. -/
lemma isBijective_congr (w : p' ≫ u = v ≫ c.functor.whiskerLeft p)
    (hp_equiv : IsCohomEquiv F (freeAb.map p)) (hp'_equiv : IsCohomEquiv F' (freeAb.map p')) :
    c.IsBijective (freeAbMap u) ↔ c.IsBijective (freeAbMap v) := by
  calc c.IsBijective (freeAbMap u)
      ↔ ∀ r : ℕ, BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap u) n) r :=
        allBijective_iff_forall_bijectiveUpTo
    _ ↔ ∀ r : ℕ, BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap v) n) r :=
        forall_congr' fun r ↦ bijectiveUpTo_congr w hp_equiv hp'_equiv
    _ ↔ c.IsBijective (freeAbMap v) := allBijective_iff_forall_bijectiveUpTo.symm

end Comparison

end ComparisonDescent

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.DenseSubfunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.IsCohomDense end GRHReadable.New.Variety.IsCohomDense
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

/-!
## Closed classes of functors

Properties of closed classes of functors C → Ab (`New.Variety.IsClosedClass`), used to prove a
property of ℤ[Y] for many set-valued functors Y by cutting them up.
-/

namespace New.Variety

/-!
## Relations among pull-backs from the relation locus

For finitely many maps `f i : W ⟶ Y` of set-valued functors and integers `c i`,
`New.Variety.relationLocus c f` is the subfunctor of the points `x` of `W` at which the formal sum
`∑ c i [f i x]` vanishes. If its inclusion into `W` is an equivalence for `F`, the same relation
holds among the pull-backs along the `f i` on cohomology.
-/

/-!
## Partitions along idempotents and Zariski descent

Here `ι` attaches a commutative ring to each object of `C`, and `New.Variety.HasPartitions ι F` says
that objects can be cut along idempotents and that `F` respects products of two rings.
-/

section Partitions

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.IsCohomDense _root_.RingHom _root_.CategoryTheory.Limits _root_.GRHReadable.New.Variety.H

-- `hF` is not used below; the lemmas that need it take it as an argument. The variable fixes the
-- type elaborated for `elemKillingMaps`.
variable {C : Type 1} [Category C]
  {Y : C ⥤ Type 1} {ι : C ⥤ CommRingCat} {F : AbFunctor C} {A : C} (hF : HasPartitions ι F)
  (e : ι A)

/-- Let U be a subfunctor of Hom(A,−) and z: A → L a member of U. If every member of U factors
uniquely through z, then z represents U: the map Hom(L,D) → U(D) is bijective for every D. -/
lemma pointMap_bijective_of_existsUnique {L : C} (U : Subfunctor (reprBy A)) (z : U.toFunctor L)
    (h_unique : ∀ (D : C) (y : A ⟶ D), .up y ∈ U D → ∃! a : L ⟶ D, z.val.down ≫ a = y) :
    AllBijective fun D : C ↦ pointMap z D := by
  refine fun D ↦ (bijective_iff_existsUnique _).mpr fun y ↦ ?_
  -- equality in `U.toFunctor D` is equality of the underlying maps
  exact (Equiv.ulift.existsUnique_congr fun _ ↦ Subtype.ext_iff.trans ULift.ext_iff).mpr
    (h_unique D _ y.property)

/-- Let `f : E → B` satisfy `New.Variety.IsComparableRing`: any `a`, `b` in `B` have an idempotent
`e` of `E` with `a ∣ f e * b` and `b ∣ (1 - f e) * a`. Then an element `g` outside a maximal ideal
`m` divides some `f e` outside `m` with `e` idempotent. -/
lemma exists_dvd_idempotent_of_notMem {E B : Type*} [Mul E] [CommRing B] {f : E → B}
    (h_compare : IsComparableRing f) {m : Ideal B} {g : B} (hm : IsMaximal m) (hg : g ∉ m) :
    ∃ e : E, f e ∉ m ∧ IsIdempotentElem e ∧ g ∣ f e := by
  -- Write `b * g + d = 1` with `d ∈ m`, and compare `g` with `d`.
  obtain ⟨b, d, hd, h_one⟩ := hm.exists_inv hg
  obtain ⟨e, he, ⟨a, ha⟩, h_dvd⟩ := h_compare g d
  refine ⟨e, fun hfe ↦ hg ?_, he, a + b * f e, ?_⟩
  · -- `g = (1 - f e) * g + f e * g`; the first term is a multiple of `d ∈ m`, and `f e ∈ m`
    -- would put the second in `m`.
    have h_split : g = (1 - f e) * g + f e * g := by ring
    rw [h_split]
    exact add_mem (mem_of_dvd _ h_dvd hd) (mul_mem_right g _ hfe)
  · -- `f e = f e * (b * g + d)` and `f e * d = g * a`.
    linear_combination ha - f e * h_one

end Partitions

/-! ## Pull-back along composites and equivalences over dense subfunctors -/

end New.Variety

/-!
## Locally constant coefficients on test rings

`New.Variety.hasPartitions_locConstCoeff`: test rings (`New.Variety.IsTest`) can be cut along
idempotents, and the coefficient `New.Variety.locConstCoeff Λ` of locally constant functions
`Spec A → Λ` turns a product of two rings into a product of groups.
-/

section LocConstPartitions

open _root_.PrimeSpectrum _root_.ULift _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient

namespace New.Variety

/-- In a test ring (a ring satisfying `IsTest`; the proof uses only that such a ring is reduced) the
ideal generated by an idempotent is radical. -/
lemma IsTest.isRadical_span_idempotent {A : Type*} [CommRing A] (h : IsTest A) {e : A}
    (he : IsIdempotentElem e) :
    (span {e}).IsRadical := by
  -- `(e)` is the annihilator of `1 - e`. If `x ^ n * (1 - e) = 0` then `x * (1 - e)` is nilpotent,
  -- hence zero in the reduced ring `A`.
  rw [← he.ker_toSpanSingleton_one_sub_eq_span]
  intro x ⟨n, hn⟩
  refine h.isReduced.eq_zero _ ⟨n + 1, ?_⟩
  have hn_zero : x ^ n * (1 - e) = 0 := by simpa using hn
  calc (LinearMap.toSpanSingleton A A (1 - e)) x ^ (n + 1)
      = x ^ (n + 1) * (1 - e) ^ (n + 1) := by
        rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_pow]
    _ = x * (x ^ n * (1 - e)) * (1 - e) ^ n := by ring
    _ = 0 := by rw [hn_zero, mul_zero, zero_mul]

end New.Variety

end LocConstPartitions
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.FilteredLimits
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Continuity of cohomology along filtered limits, via test rings and relatively affine maps

The cohomology of a set-valued functor `Y` on rings is Hⁿ(Y) = Extⁿ(ℤ[Y], F). Here ℤ[Y] is the free
abelian group functor, and h_A = Hom(A, −) is the functor represented by `A`. The question is when
Hⁿ turns a cofiltered limit of functors into a filtered colimit of groups. Cohomology is computed on
test rings, with coefficients the locally constant functions to an abelian group Λ. Test rings have
no higher cohomology, and their cohomology commutes with filtered colimits. Relatively affine maps
are maps whose pull-backs to representable functors are representable.

## Main definitions and results

* `New.Variety.ContinuousUpTo`: for a cone `c` over a cofiltered diagram `D` of set-valued functors,
  the maps colim_j Hⁿ(D j) → Hⁿ(c.pt) satisfy the first `r` conditions of
  `New.Variety.BijectiveUpTo`.
* `New.Variety.ContinuousUpTo.of_cech`: the property descends along covers, by
  `New.Variety.cech_descent_step`.
* `New.Variety.continuousUpTo_locConstCoeff`: the cohomology of test rings, with locally constant
  coefficients, commutes with filtered colimits.
* `New.Variety.Envelope.exists_natTrans_isTest_and_factors`: a functorial map θ : A → E(A) to a test
  ring through which, for A in a given family, every map to a test ring factors.
* `New.Variety.IsCohomContinuous`: continuity over X, for coefficients Λ. On a filtered inverse
  system of functors affine over X, the cohomology of the limit is the colimit of the cohomologies.
  `New.Variety.IsCohomContinuous.of_isRelAffine` passes it to functors affine over X.
* `New.Variety.IsCohomContinuous.of_hasCohomDenseImage`: continuity holds over Y if a representable
  functor h_T maps to Y by a map that is affine and has dense image.

Notions from other files:
* `New.Variety.IsTest`: A is a test ring: reduced, absolutely integrally closed, and any a, b admit
  an idempotent e with a ∣ eb and b ∣ (1 − e)a. `New.Variety.TestRing` is their category.
* `New.Variety.IsCover`: p: E → Y is a cover for F: the inclusion of the image of p in Y induces
  bijections on Ext^n(Z[−],F) for all n.
* `New.Variety.locConstCoeff`: For an abelian group Λ, the coefficient functor on test rings sending
  A to the group of locally constant functions Spec A → Λ.
* `New.Variety.BijectiveUpTo`: for maps f_n : A_n → B_n, the first r of the conditions f₀
  injective, f₀ surjective, f₁ injective, f₁ surjective, and so on.

## Relation to the literature

Known result: Descent of torsion étale cohomology along v-covers, with excision, transfer and
limits. Here cohomology is defined as Ext of presheaves on test rings. The local rings of a test
ring are valuation rings of algebraically closed fields. Descent, excision, transfer and limits are
proved from this definition, while equality with étale cohomology is neither proved nor used.
Source: Scholze, Berkovich Motives, arXiv 2412.03382 (2024), Thm 4.1 and Lemmas 4.7, 4.8 (descent
and limits from finitary functors on test rings); Bhatt, Mathew, The arc-topology, Duke Math. J. 170
(2021), Prop 5.2, Thm 5.4; Stacks project, Tag 09YQ; Scholze, Étale cohomology of diamonds,
7.15-7.16.

See also `Lib.Cohomology.ProperBaseChange.Theorem`.
-/

noncomputable section

namespace New.Variety

/-!
## The colimit condition for cohomology along cofiltered systems

* `New.Variety.IsFilteredColimit`: a cocone of abelian groups is a filtered colimit, stated on
  elements; by `New.Variety.isFilteredColimit_iff_bijective` this holds exactly when the map from
  the colimit to the vertex is bijective.
* `New.Variety.ContinuousUpTo` and `New.Variety.ContinuousUpTo.of_cech`: continuity of
  cohomology up to a level, and its descent along covers.
-/

section FilteredColimits

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.AddCommGrpCat _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.Limits.colimit _root_.CategoryTheory.Arrow _root_.CategoryTheory.MorphismProperty.Arrow _root_.GRHReadable.New.Variety.LongExactSeq _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison

variable {C : Type 1} [Category C] {F : AbFunctor C}
  {J : Type} [SmallCategory.{0} J] [IsFiltered J] {D : Jᵒᵖ ⥤ C ⥤ Type 1} {T : Type*} [Category* T]

-- Built by hand rather than from Mathlib's `extFunctor`, with which the kernel check of
-- `ContinuousUpTo.of_cech` is much heavier.
/-- The contravariant functor sending Φ: T → (functors from C to abelian groups) to the
contravariant functor t ↦ Ext^n(Φ(t),F) from T to abelian groups. For Φ = `freeAb` its value
`(cohomologyFunctor F n).obj ⟨freeAb⟩` is Y ↦ Hⁿ(Y) = Ext^n(ℤ[Y],F). -/
abbrev cohomologyFunctor (F : AbFunctor C) (n : ℕ) : (T ⥤ AbFunctor C)ᵒᵖ ⥤ Tᵒᵖ ⥤ AddCommGrpCat :=
  opHom T (AbFunctor C) ⋙ (whiskeringRight (Tᵒᵖ) ((AbFunctor C)ᵒᵖ) AddCommGrpCat).obj
    { obj N := .of (H N.unop F n)
      map α := ofHom (map F α.unop n)
      map_id := by aesop
      map_comp _ _ := ext (map_comp _ _) }

/-- Continuity of cohomology up to a level. For a cone `c` over a cofiltered system `D j` of
set-valued functors, `ContinuousUpTo F c : ℕ → Prop` is a predicate on the level `r`:
`ContinuousUpTo F c r` says that the canonical maps colim_j Extⁿ(ℤ[D j], F) → Extⁿ(ℤ[c.pt], F)
satisfy the first `r` of the conditions of `New.Variety.BijectiveUpTo` (injective in degree 0,
surjective in degree 0, injective in degree 1, …). -/
def ContinuousUpTo (F : AbFunctor C) (c : Cone D) : ℕ → Prop :=
  BijectiveUpTo fun n : ℕ ↦
    desc _ (((cohomologyFunctor F n).obj ⟨freeAb⟩).mapCocone (coconeRightOpOfCone c))

attribute [local instance] preservesSmallestFilteredColimits_of_preservesFilteredColimits

end FilteredColimits

/-!
## Acyclicity of test rings and filtered colimits of test rings

* `New.Variety.isFilteredColimit_locConstSpec`: locally constant functions on the spectrum commute
  with filtered colimits of rings.
* `New.Variety.IsAcyclicOver.of_bijective`: `q : T ⟶ testIncl ⋙ reprBy B` is acyclic over `B` if `B`
  is a test ring and `q` is bijective on points.
* `New.Variety.IsTest.filtered_colimit`: a filtered colimit of test rings is a test ring.
-/

section AcyclicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.colimit _root_.CategoryTheory.Limits.Concrete _root_.Function _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.LocallyConstant _root_.PrimeSpectrum _root_.GRHReadable.New.Variety.Comparison _root_.ULift _root_.CategoryTheory.ULift _root_.CategoryTheory.IsFiltered _root_.CategoryTheory.Limits.IsFiltered

variable {Λ : Ab} {J : Type _}
  {B B' : CommRingCat} {T T' : TestRing ⥤ Type 1} (q : T ⟶ testIncl ⋙ reprBy B)
  {q' : T' ⟶ testIncl ⋙ reprBy B'} [SmallCategory J] [IsFiltered J] {L : J ⥤ CommRingCat}

/-- Locally constant `Λ`-valued functions on the prime spectrum commute with filtered colimits of
rings: if the cocone `c` of rings over `L` is a colimit on elements (every element of `c.pt` comes
from some stage, `h_surj`; an element killed in `c.pt` is killed at a later stage, `h_zero`), then
a function vanishing on the spectrum of `c.pt` vanishes at a later stage, and every function on it
comes from some stage. -/
lemma isFilteredColimit_locConstSpec {c : Cocone L}
    (h_surj : ∀ y : c.pt, ∃ (j : J) (x : L.obj j), c.ι j x = y)
    (h_zero : ∀ (j : J) (x : L.obj j), c.ι j x = 0 → ∃ (i : J) (f : j ⟶ i), L.map f x = 0) :
    IsFilteredColimit ((locConstSpec Λ).mapCocone c) := by
  refine ⟨fun j x hx ↦ ?_, fun y ↦ ?_⟩
  · -- the zero set of `x` is that of an idempotent `e`, whose image in `c.pt` lies in every prime
    obtain ⟨e, he, h_locus⟩ :
        ∃ e : L.obj j, IsIdempotentElem e ∧ {p | x.toFun p = 0} = zeroLocus {e} :=
      isClopen_iff_zeroLocus.mp ((LocallyConstant.isLocallyConstant x).isClopen_fiber 0)
    have h_nil : IsNilpotent (c.ι.app j e) := by
      refine nilpotent_iff_mem_prime.mpr fun P hP ↦ ?_
      -- `x` vanishes at the image of `P` in the spectrum of `L.obj j`
      have h_val : x.toFun (comap (c.ι.app j).hom ⟨P, hP⟩) = 0 :=
        congrArg (fun g : LocallyConstant (PrimeSpectrum c.pt) Λ ↦ g ⟨P, hP⟩) hx
      exact h_locus.le h_val rfl
    -- so `e` vanishes in `c.pt`, hence at a later stage `i`, and `x` vanishes there
    obtain ⟨i, f, hf⟩ := h_zero j e ((he.map _).eq_zero_of_isNilpotent h_nil)
    exact ⟨i, f, ext fun p ↦ h_locus.ge (by simp [mem_zeroLocus, hf])⟩
  · -- it suffices to lift the function that is `a` on the locus of an idempotent and `0` elsewhere
    obtain ⟨z, hz⟩ : y ∈ (desc (C := Ab) _ ((locConstSpec Λ).mapCocone c)).hom.range := by
      refine locallyConstant_mem_of_indicator (fun a e he ↦ ?_) y
      obtain ⟨j, e, rfl⟩ := h_surj e
      -- a representative of the idempotent becomes idempotent at a later stage
      obtain ⟨i, f, hf⟩ := h_zero j (e * e - e) (by simp [he.eq])
      have h_idem : IsIdempotentElem (L.map f e) := by rwa [map_sub, map_mul, sub_eq_zero] at hf
      -- the indicator of `L.map f e` at stage `i` maps to the indicator of the image of `e`
      let ind : LocallyConstant (PrimeSpectrum (L.obj i)) Λ :=
        indicator (LocallyConstant.const _ a) (isClopen_iff.mpr ⟨L.map f e, h_idem, rfl⟩)
      simpa only [← c.w f] using ⟨_, ι_desc_apply ((locConstSpec Λ).mapCocone c) i ind⟩
    obtain ⟨j, x, rfl⟩ := colimit_exists_rep _ z
    exact ⟨j, x, by simpa using hz⟩

variable {q}

/-- A filtered colimit of test rings, taken in commutative rings, is a test ring: absolutely
integrally closed, comparable for divisibility after splitting by an idempotent, and reduced. -/
lemma IsTest.filtered_colimit (hL : ∀ j : J, IsTest (L.obj j)) : IsTest ↑(colimit L) := by
  classical
  -- every element `x` of the colimit has a representative `y x` at a stage `j x`
  choose j y hy using colimit_exists_rep L
  -- the elements of a finite set `s` have representatives `z s x` at one common stage
  have h_common (s : Finset ↑(colimit L)) (x : ↑(colimit L)) (hx : x ∈ s) :
      ∃ w : L.obj (sup (s.image j) ∅), ι L (sup (s.image j) ∅) w = x :=
    ⟨_, (w_apply L (toSup (s.image j) ∅ (Finset.mem_image_of_mem j hx)) (y x)).trans (hy x)⟩
  choose! z hz using h_common
  refine ⟨⟨fun P ↦ ?_⟩, fun f g ↦ ?_, ⟨fun x ⟨n, hn⟩ ↦ ?_⟩⟩
  · -- the coefficients of `P` lift to one stage, where the lift has a root
    exact (hL _).exists_root_of_coeffs_subset_range fun x hx ↦ ⟨z P.coeffs x, hz P.coeffs x hx⟩
  · -- compare representatives of `f` and `g` at one stage, and map the idempotent to the colimit
    obtain ⟨e, he_idem, h_f_dvd, h_g_dvd⟩ := (hL _).isComparableRing (z {f, g} f) (z {f, g} g)
    refine ⟨ι L _ e, he_idem.map (ι L _).hom, ?_, ?_⟩
    · simpa [hz {f, g}] using map_dvd (ι L _).hom h_f_dvd
    · simpa [hz {f, g}] using map_dvd (ι L _).hom h_g_dvd
  · -- a representative of `x ^ n` vanishes at a later stage `i`, which is reduced
    have h_pow : ι L (j x) (y x ^ n) = ι L (j x) 0 := by rw [map_pow, hy x, hn, map_zero]
    obtain ⟨i, f, h_fg⟩ := ((isColimit L).eq_iff' (y x ^ n) 0).mp h_pow
    have h_zero : L.map f (y x) = 0 :=
      (hL i).isReduced.eq_zero _ ⟨n, by rw [← map_pow, h_fg, map_zero]⟩
    rw [← hy x, ← w_apply L f (y x), h_zero, map_zero]

/-- The functor restricting a set-valued functor on commutative rings to the full subcategory of
test rings, by precomposition with the inclusion. -/
abbrev onTests : (CommRingCat ⥤ Type 1) ⥤ TestRing ⥤ Type 1 := restrictAlong (D := Type 1) testIncl

end AcyclicTests

end New.Variety

/-!
## A functorial test-ring envelope

There are too many test rings to take the product of all of them, so the maps from a given ring to
test rings are cut down to a small family.

* `New.Variety.Envelope.IsSolution`, `New.Variety.Envelope.IsSolutionClosed`: a list of equations,
  and the injective ring maps whose image holds a solution of each solvable equation with
  coefficients in the image.
* `New.Variety.Envelope.exists_isSolutionClosed`: every map B → V factors through such a subring of
  V, which is a quotient of one polynomial ring over B (its variables
  `New.Variety.Envelope.SolutionName` name solutions).
* `New.Variety.Envelope.IsSolutionClosed.isTest`: such a subring of a test ring is a test ring.
-/

section TestEnvelope

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.MvPolynomial _root_.Ideal.Quotient

variable (B : Type _) {W V J : Type} [CommRing B] [CommRing W] [CommRing V] (g : W →+* V)

namespace New.Variety.Envelope

variable {B g}

/-- If `g : W →+* V` is solution-closed (`IsSolutionClosed`: `g` is injective, and every equation of
the kind `IsSolution` with coefficients in `g(W)` that has a solution in `V` already has one in
`g(W)`), and `V` is a test ring (`IsTest`: reduced, absolutely integrally closed, and any `a, b`
admit an idempotent `e` with `a ∣ e b` and `b ∣ (1 − e) a`), then `W` is a test ring. The reason is
that roots of monic polynomials, the idempotents that compare two elements, and reducedness all pull
back along `g`. -/
lemma IsSolutionClosed.isTest (h : IsSolutionClosed g) (hV : IsTest V) : IsTest W := by
  have h_dvd_iff {a b : W} : g a ∣ g b ↔ a ∣ b := h.map_dvd_iff
  obtain ⟨hg_inj, hg_closed⟩ := h
  have hV_reduced : IsReduced V := hV.isReduced
  refine { toIsAbsIntegrallyClosed := ⟨fun P h_monic h_deg ↦ ?_⟩, isComparableRing := fun x y ↦ ?_,
           isReduced := isReduced_of_injective g hg_inj }
  · -- `P(x) = 0` is equation number `n + 2` for the `n = P.natDegree + 1` coefficients of `P`
    obtain ⟨x, hx⟩ := hV.toIsAbsIntegrallyClosed.exists_eval₂_eq_zero g h_monic h_deg
    have h_sol : ∃ x : V, IsSolution (g ∘ P.coeff) x (P.natDegree + 3) :=
      ⟨x, show ∑ k ∈ Finset.range (P.natDegree + 1), (g ∘ P.coeff) k * x ^ k = 0 by
        simpa [P.eval₂_eq_sum_range] using hx⟩
    obtain ⟨x, hx⟩ := hg_closed (P.natDegree + 3) P.coeff h_sol
    change ∑ k ∈ Finset.range (P.natDegree + 1), (g ∘ P.coeff) k * g x ^ k = 0 at hx
    have h_sum : g (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x ^ k) = g 0 := by
      simpa using hx
    exact ⟨x, (P.eval_eq_sum_range x).trans (hg_inj h_sum)⟩
  · -- equation `0` for the coefficients `x, y`; divisibility descends along `g`
    have h_sol : ∃ e : V, IsSolution (g ∘ fun k ↦ [x].getD k y) e 0 :=
      hV.isComparableRing (g x) (g y)
    obtain ⟨e, he_sol⟩ := hg_closed 0 (fun k ↦ [x].getD k y) h_sol
    change IsIdempotentElem (g e) ∧ g x ∣ g e * g y ∧ g y ∣ (1 - g e) * g x at he_sol
    obtain ⟨he_idem, h_dvd_x, h_dvd_y⟩ := he_sol
    refine ⟨e, ?_, ?_, ?_⟩
    · exact hg_inj ((map_mul g e e).trans he_idem.eq)
    · rwa [← h_dvd_iff, map_mul]
    · rwa [← h_dvd_iff, map_mul, map_sub, map_one]

end New.Variety.Envelope

end TestEnvelope

/-!
## Relatively affine maps, zero loci and unit loci

Relative representability for functors from rings to sets (`New.Variety.PointFunctor`):
`New.Variety.IsRelAffine p` says that the pull-back of `p` along each point `reprBy A ⟶ Y` is
representable. This is the analogue of an affine morphism.

* It is stable under pull-back and composition (`New.Variety.IsRelAffine.baseChange`,
  `New.Variety.IsRelAffine.comp`).
* `New.Variety.unitPoints_le_range_reprMap`: for a localisation `L` of `R` at `M`, the unit locus of
  `M` lies in the image of `reprBy L`.
* `New.Variety.isRelAffine_zeroPoints`: the inclusion of a zero locus is relatively representable.
-/

/-!
## Continuity of cohomology from an affine atlas

* `New.Variety.IsCohomContinuous.isFilteredColimit_antitoneFamily`,
  `New.Variety.IsCohomContinuous.isFilteredColimit_adjoin`: the two forms used later, for a
  decreasing family of subfunctors and for base change to the finitely generated subalgebras of an
  algebra.
-/

section ContinuityAtlas

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.IsLimit _root_.CategoryTheory.Limits.colimit _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.essImage _root_.CategoryTheory.Over _root_.CategoryTheory.Comma _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.Subalgebra _root_.Algebra _root_.CategoryTheory.Algebra _root_.CategoryTheory.CostructuredArrow.CreatesConnected _root_.Types _root_.CategoryTheory.Types _root_.CategoryTheory.Limits.Types _root_.CategoryTheory.Limits.Types.FilteredColimit _root_.Preorder

namespace New.Variety

variable {X Y W : PointFunctor} (s : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false

/-- For s: X → Y, the base change functor from functors over Y to functors over X, sending E → Y
to X ×_Y E → X. -/
def pullbackOver : Over Y ⥤ Over X where
  obj Z := Over.mk (fibreProd.fst s Z.hom)
  map f :=
    homMk
      { app B := ↾fun x ↦ ⟨(x.1.1, f.left.app B x.1.2), congr(($f.w) B _) ▸ x.2⟩
        naturality := by aesop_cat (add simp fibreProd) }

instance instIsRightAdjointOverPointFunctorPullbackOver : (pullbackOver s).IsRightAdjoint where
  exists_leftAdjoint :=
    ⟨_,
      ⟨(mapPullbackAdj s).ofNatIsoRight
        (NatIso.ofComponents (fun _ ↦ isoMk isPullback_fibreProd.isoPullback)
          fun f ↦ OverMorphism.ext (by cat_disch)).symm⟩⟩

/-! ### Continuity and its first consequences -/

variable {Λ : Ab} {R : CommRingCat} {S : CommRingCat} (s : X ⟶ reprBy R) {T : CommRingCat}
  {α : Type*} [Preorder α] {V : α → Subfunctor Y} (hV : Antitone V)

/-- For s: X → h_R, the contravariant functor sending an R-algebra S to the functor X ×_{h_R}
h_S, forgetting its projection to X. -/
def baseChangeFunctor : (Under R)ᵒᵖ ⥤ PointFunctor :=
  ((opEquivOpUnder R).inverse ⋙ Over.post uliftCoyoneda ⋙ pullbackOver s) ⋙ Over.forget X

/-- The `(m + 1)`-fold fibre power, as a functor on maps of sets, is corepresented by the map from
`m + 1` points to one point; in particular it preserves limits. -/
lemma isCorepresentable_cech (m : ℕ) :
    (cech (D := Arrow (Type 1)) Arrow.leftToRight m).IsCorepresentable :=
  -- a map from this arrow to `f` is a tuple of `m + 1` points of the source with the same image
  ⟨Types.isTerminalPUnit.from (ULift (Fin (m + 1))),
    ⟨{ homEquiv {f} :=
         { toFun g := (cech (D := Arrow (Type 1)) Arrow.leftToRight m).map g ⟨.up, fun _ _ ↦ rfl⟩
           invFun e := ⟨↾fun i ↦ e.val i.down, ↾fun _ ↦ f.hom (e.val 0), congr(↾fun _ ↦
             $(e.prop _ 0))⟩
           left_inv g := Arrow.hom_ext _ _ rfl congr(↾fun _ ↦ $(g.w) _) } }⟩⟩

end New.Variety

end ContinuityAtlas

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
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

instance instAdditiveModuleCatTensorWith : (tensorWith (S := S) T M).Additive where
  map_add {X Y : ModuleCat S} {f g : X ⟶ Y} :=
    Hom.ext (map_add (AlgebraTensorModule.lTensor T M) f.hom g.hom)

/-! ### Cells and p-adic tests -/

namespace PadicTest

end PadicTest

open _root_.GRHReadable.New.Variety.PadicTest _root_.Int

/-! ### Completion, Witt vectors and functors of points -/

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

/-- For an M-algebra S there is a ring map f from the locally constant functions Spec S → M to S
such that, for every prime q, f(x) and x(q) have the same image in the localisation S_q. -/
lemma exists_ringHom_of_locallyConstant :
    ∃ f : LocallyConstant (PrimeSpectrum S) M →+* S,
      ∀ (x : LocallyConstant (PrimeSpectrum S) M) (q : PrimeSpectrum S),
      algebraMap S (Localization.AtPrime q.asIdeal) (f x) =
        algebraMap M (Localization.AtPrime q.asIdeal) (x q) := by
  -- A locally constant `x` gives the section `q ↦ x q` of the structure sheaf, and global sections
  -- come from `S`.
  have h_sec (x : LocallyConstant (PrimeSpectrum S) M) :
      ∃ s : S, ∀ q : PrimeSpectrum S, toPiLocalization S s q = algebraMap M _ (x q) := by
    obtain ⟨s, hs⟩ := toOpenₗ_top_bijective.surjective
      ⟨fun q ↦ algebraMap M (Localizations S q.val) (x q.val), fun q ↦ by
        -- On the open fibre `U` of `x` through `q` the section is the fraction `x q / 1`.
        let U : TopologicalSpace.Opens (PrimeSpectrum S) :=
          ⟨x ⁻¹' {x q.val}, x.isLocallyConstant {x q.val}⟩
        have hq : q.val ∈ U := rfl
        refine ⟨U, hq, homOfLE le_top, algebraMap M S (x q.val), 1, fun q' ↦
          ⟨(ne_top_iff_one _).mp q'.val.isPrime.ne_top, ?_⟩⟩
        have h_fibre : x q'.val = x q.val := q'.property
        rw [← h_fibre]
        rfl⟩
    exact ⟨s, fun q ↦ congrArg (fun σ ↦ σ.val ⟨q, trivial⟩) hs⟩
  choose toFun hf using h_sec
  -- Each ring map axiom is checked after the injective map `toPiLocalization S`, that is, in
  -- every localisation, where it holds by `hf`.
  refine ⟨{ toFun, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  all_goals simp [← (toPiLocalization_injective S).eq_iff, funext_iff, hf]

/-- Let f : S → S' be a ring map such that any two elements of S' become comparable for divisibility
after the partition given by f(e), for an idempotent e of S (`New.Variety.IsComparableRing`). Then
pull-back of locally constant Λ-valued functions from Spec S to Spec S' is onto. -/
lemma comapAddMonoidHom_surjective_of_isComparableRing (h_comparable : IsComparableRing f) :
    Surjective (comapAddMonoidHom (Z := Λ) ⟨PrimeSpectrum.comap f, continuous_comap f⟩) := by
  -- It suffices to hit the function equal to `a` on the locus of an idempotent `y`.
  refine locallyConstant_mem_of_indicator (S := AddMonoidHom.range _) fun a y hy ↦ ?_
  obtain ⟨e, he, h₁, h₂⟩ : ∃ e : S, IsIdempotentElem e ∧
      y ∣ f e * (1 - y) ∧ 1 - y ∣ (1 - f e) * y := h_comparable y (1 - y)
  -- Multiply `h₁` by `1 - y` and `h₂` by `y`: both `f e (1 - y)` and `(1 - f e) y` vanish.
  have h_fe_mul : f e * (1 - y) = 0 := by grind [dvd_def, IsIdempotentElem]
  have h_mul_y : (1 - f e) * y = 0 := by grind [dvd_def, IsIdempotentElem]
  obtain rfl : f e = y := by linear_combination h_fe_mul - h_mul_y
  exact ⟨indicator (LocallyConstant.const _ a) (isClopen_iff.2 ⟨e, he, rfl⟩), rfl⟩

/-! ### The element p♭ -/

/-! ### Reduction modulo an integer, flatness and torsion -/

end ReductionModP

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.CohomologyBaseChange
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Function _root_.Module _root_.Module.Flat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.LongExactSeq _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor

variable {C C' : Type 1} [Category C] [Category C']
  {S T M : Type} [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M]
  [Module T M] [IsScalarTower S T M]
  {Φ : C ⥤ ModuleCat S} {Φ' : C' ⥤ ModuleCat S} {φ : C' ⥤ C} {N K : AbFunctor C} {N' : AbFunctor C'}
  {n : ℕ} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)

/-- `IsAcyclicAt φ F B` says that restriction along φ (the comparison `Comparison.restrict φ F`,
taken with α = `freeAbMap` of the identity of h_B∘φ) from H^n(ℤ[h_B], F) to H^n(ℤ[Hom(B, φ –)], F∘φ)
is bijective for all n; so the latter is F(B) in degree 0 and zero in positive degree. -/
abbrev IsAcyclicAt (φ : C' ⥤ C) (F : AbFunctor C) (B : C) : Prop :=
  IsBijective (Comparison.restrict φ F) (freeAbMap (𝟙 (φ ⋙ reprBy B)))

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
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.Subgroup.FixesLeft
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

/-! ### Total cohomology and the Yoneda product -/

namespace TotalH

attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.comp_of
attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.map_def
lemma map_map (Θ : (C' ⥤ Ab) ⥤ AbFunctor A) [IsExactFunctor (C' := A) Θ] (x : TotalH N F) :
    map Θ (map Φ x) = map (Φ ⋙ Θ) x := by aesop (add simp mapExactFunctor_mapExactFunctor)

variable {Φ Ψ} {x : TotalH M N} (r : R) (y : TotalH N F)

/-- An exact functor commutes with the pull-back along a morphism `f`. -/
lemma map_pullbackAlong {f : G ⟶ M} :
    map Φ (pullbackAlong f x) = pullbackAlong (Φ.map f) (map Φ x) := by
  -- `↓`: `map_comp` has to apply before the simp lemma `map_def` unfolds it.
  simp [↓map_comp, mapExactFunctor_mk₀]

/-- An exact functor sends the extension class of a short exact sequence `S` to the extension class
of the image sequence. -/
lemma map_extClass {S : ShortComplex (AbFunctor C)} (h : S.ShortExact) :
    map Φ h.extClass.toTotalH = (h.map_of_exact Φ).extClass.toTotalH := by
  aesop (add simp mapExactFunctor_extClass)

/-- Pulling a homogeneous class back along `f` is `New.Variety.H.map` in its degree. -/
lemma pullbackAlong_of (x : H F G n) :
    pullbackAlong f (DirectSum.of (H F G) n x) = DirectSum.of (H N G) n (H.map G f n x) := by
  simp [H.map]

/-- Pulling back along `f` is `New.Variety.H.map` in every degree. -/
lemma pullbackAlong_eq_map : pullbackAlong f = DirectSum.map (H.map G f) := by
  aesop (add simp comp_of)

lemma pullbackAlong_id : pullbackAlong (𝟙 M) x = x := by
  ext
  simp [pullbackAlong_eq_map]

variable {y}

/-! ### Reassociated forms -/

variable (Φ) in
/-- An exact functor Φ respects Yoneda products: Φ(x·y)·u = Φx·(Φy·u) in total Ext. -/
lemma map_comp_assoc {K : AbFunctor C'} (u : TotalH (Φ.obj F) K) :
    comp (map Φ (comp x y)) u = comp (map Φ x) (comp (map Φ y) u) := by
  -- `↓`: `map_comp` has to apply before the simp lemma `map_def` unfolds it.
  simp [↓map_comp, comp_assoc_of_eq]

/-- `New.Variety.TotalH.mapThenComp` of a product `comp x y`, with `map Φ x` given by an
equation `h`. -/
lemma mapThenComp_comp {K : AbFunctor C'} {z : TotalH (Φ.obj M) (Φ.obj N)} {u : TotalH (Φ.obj F) K}
    (h : map Φ x = z) :
    mapThenComp Φ u (comp x y) = comp z (mapThenComp Φ u y) := by
  subst h
  exact map_comp_assoc Φ u

/-- If `comp x y = comp z w`, then the same holds after a product with any `u` on the right. -/
lemma comp_assoc_of_sq {z : TotalH M N'} {w : TotalH N' F} (h : comp x y = comp (N := N') z w)
    (u : TotalH F G) :
    comp x (comp y u) = comp z (comp w u) := by
  simp [comp_assoc_of_eq, h]

/-! ### The exact triangle and representable functors -/

/-- Exactness on total classes is tested degree by degree. Let `ξ` be a class in `Ext^e(M, N)` and
`ζ` a class in `Ext^b(G, M)` with `ζ · ξ = 0`, and suppose that every homogeneous class `y` in
`Ext(M, F)` with `ζ · y = 0` is zero or of the form `ξ · x`. Then composition with `ξ` followed by
composition with `ζ` is exact at total `Ext(M, F)`. -/
lemma exact_precomp {ξ : H M N e} {ζ : H G M b}
    (h_ker : ∀ {n : ℕ} {y : H M F n}, (∀ (m : ℕ) (hm : b + n = m), ζ.comp (c := m) y hm = 0) →
      y = 0 ∨ ∃ (a : ℕ) (ha : e + a = n) (x : Abelian.Ext N F a), ξ.comp (b := a) x ha = y)
    (h_comp : ζ.comp ξ rfl = 0) :
    Exact (comp (F := F) ξ.toTotalH) (comp ζ.toTotalH) := by
  classical
  -- The composite vanishes by `h_comp`. A class `y` killed by `ζ` is the sum of its homogeneous
  -- parts; each part is killed by `ζ`, so by `h_ker` it is zero or comes from `ξ`.
  have h_composite (x : TotalH N F) : comp ζ.toTotalH (comp ξ.toTotalH x) = 0 := by
    simp [← comp_assoc, comp_of ζ ξ rfl, h_comp]
  refine .of_comp_of_mem_range (funext h_composite) fun y hy ↦ ?_
  have h_part (z : TotalH M F) (n m : ℕ) (hm : b + n = m) :
      ζ.comp (z n) hm = comp ζ.toTotalH z m := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    | of i w =>
      subst hm
      rw [comp_of ζ w rfl]
      obtain rfl | h_ne := eq_or_ne i n
      · simp
      · simp [of_apply, h_ne]
  rw [← sum_support_of y]
  refine (comp ξ.toTotalH).range.sum_mem fun n _ ↦ ?_
  rcases h_ker (y := y n) (fun m hm ↦ by simp [h_part, hy]) with h_zero | ⟨a, ha, x, hx⟩
  · simp [h_zero]
  · exact ⟨DirectSum.of (H N F) a x, by rw [← hx, comp_of]⟩

/-- The long exact sequence of a short exact sequence `S` in the first variable, as an exact
triangle of total groups: pull-back along `S.g`, pull-back along `S.f` and composition with the
extension class are exact at each of the three vertices. -/
lemma exact_triangle (h : S.ShortExact) (F : AbFunctor C) :
    -- (a) at the classes on the middle term
    Exact (pullbackAlong (G := F) S.g) (pullbackAlong S.f) ∧
    -- (b) at the classes on the subobject
    Exact (pullbackAlong (G := F) S.f) (comp h.extClass.toTotalH) ∧
    -- (c) at the classes on the quotient
    Exact (comp (F := F) h.extClass.toTotalH) (pullbackAlong S.g) := by
  -- By `exact_precomp` it is enough to argue degree by degree, in the long exact Ext sequence `L`.
  let L := LongExactSeq.contravariant h F
  have h_f_g : (mk₀ S.f).comp (mk₀ S.g) rfl = 0 := by simp
  have h_extClass_f : h.extClass.comp (mk₀ S.f) rfl = 0 := by simp
  have h_g_extClass : (mk₀ S.g).comp h.extClass rfl = 0 := by simp
  refine ⟨exact_precomp (fun {n y} hy ↦ ?_) h_f_g,
    exact_precomp (fun {n y} hy ↦ ?_) h_extClass_f,
    exact_precomp (fun {n y} hy ↦ ?_) h_g_extClass⟩
  · exact .inr ⟨n, zero_add n, (L.exact_f_g n y).1 (hy n (zero_add n))⟩
  · exact .inr ⟨n, zero_add n, (L.exact_g_delta n y).1 (hy (n + 1) (add_comm 1 n))⟩
  · rcases n with _ | n
    · -- in degree 0 nothing comes from the extension class, but the first map is injective
      exact .inl ((injective_iff_map_eq_zero (L.f 0)).1 L.injective_f y (hy 0 rfl))
    · exact .inr ⟨n, add_comm 1 n, (L.exact_delta_f n y).1 (hy (n + 1) (zero_add (n + 1)))⟩

end TotalH

/-- A cohomological equivalence `f` (each pull-back `H.map G f n` is bijective) gives a bijection on
total cohomology with coefficients in `G`. -/
lemma IsCohomEquiv.bijective_pullbackAlong (h : IsCohomEquiv G f) :
    Bijective (TotalH.pullbackAlong (G := G) f) := by
  rw [TotalH.pullbackAlong_eq_map]
  exact (congrAddEquiv fun n ↦ .ofBijective _ (h n)).bijective

/-! ### External products -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.RelativeChains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- Let u: V' → V, φ: ℤ[V'] → N and S ⊂ N(A) a subgroup containing φ[x] − φ[y] when u(x) = u(y)
and φ[x] when u(x) ∈ U(A). Then φ maps the kernel of ℤ[V'(A)] → ℤ[V(A)]/ℤ[U(A)] into S. -/
lemma relFreeAb.mem_of_map_eq_zero (φ : freeAb V' ⟶ N) {A : C} (S : AddSubgroup (N.obj A))
    (h_fib : ∀ x y : V'.obj A,
      u A x = u A y → φ A (FreeAbelianGroup.of x) - φ A (FreeAbelianGroup.of y) ∈ S)
    (h_over : ∀ x : V'.obj A, u A x ∈ U A → φ A (FreeAbelianGroup.of x) ∈ S)
    (t : (freeAb.obj V').obj A) (ht : (freeAb.map u ≫ π U) A t = 0) :
    φ A t ∈ S := by
  classical
  -- The map `x ↦ φ[x] mod S` is constant on the fibres of `u`, so it extends (by zero) to `V(A)`.
  -- The additive map `l` on `ℤ[V(A)]` so defined kills `ℤ[U(A)]`, where the image of `t` lies.
  let g : V' A → N A ⧸ S := fun x ↦ mk' S (φ A (of x))
  have hg : FactorsThrough g (u A) := fun x y hxy ↦ eq_iff_sub_mem.2 (h_fib x y hxy)
  let l : freeAb V A →+ N A ⧸ S := FreeAbelianGroup.lift (extend (u A) g 0)
  have h_fac : l.comp (freeAb.map u A).hom = (mk' S).comp (φ A).hom :=
    lift_ext _ _ fun x ↦ (lift_apply_of ..).trans (hg.extend_apply _ x)
  have h_kill : l.comp (freeAb.map U.ι A).hom = 0 := by
    refine lift_ext _ _ fun y ↦ (lift_apply_of _ y.val).trans ?_
    -- for `y` in `U(A)`, `l [y] = 0`: a preimage `x` of `y` under `u` has `u x ∈ U(A)`, and with no
    -- preimage `l [y] = 0` by definition
    refine dite_eq_right_iff.2 fun hx ↦ (eq_zero_iff _).2 (h_over _ ?_)
    rw [hx.choose_spec]
    exact y.property
  obtain ⟨s, hs⟩ : freeAb.map u A t ∈ (freeAb.map U.ι A).hom.range := (eq_zero_iff _).1 ht
  refine (eq_zero_iff _).1 ?_
  calc mk' S (φ A t) = l (freeAb.map u A t) := (DFunLike.congr_fun h_fac t).symm
    _ = l (freeAb.map U.ι A s) := congrArg l hs.symm
    _ = 0 := DFunLike.congr_fun h_kill s

/-! ### Locally zero functors, locally bijective maps and the transfer -/

end New.Variety

end RelativeChains

/-! ## Gluing relative classes over a finite cover and products of pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.PlaceSpace
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The space of places of residue fields and its properness over the base

Spaces are functors from rings to sets (`New.Variety.PointFunctor`). For `s : Z ⟶ reprBy D` and a
point `x ∈ Z(C)`, the ring map under `x` is `baseRingMap s x : D ⟶ C`. The space of places is a form
of the Riemann–Zariski space. It is used to cover a proper functor `Z` over `D`.

A place of a `D`-algebra `P` is a prime `q` of `P` together with a valuation ring of `κ(q)` over
`D`. For `α : D ⟶ P`, the ring `T = prodValuationRing α` is the product of these valuation rings.
Each `t ∈ P` is a ratio `a t / b t` in it, with `a = numerator` and `b = denominator`. The space of
places `W` of a valuative lift `z`, with `z.point ∈ Z(T)`, has as points over `C` the classes of
maps `f : T → C`. Two maps are identified if they give the same point `Z.map f z.point` of `Z(C)`
and the same ratios `(f (a t) : f (b t))`.

* `New.Variety.IsProperOver`: properness, as a closed diagonal and a valuative criterion.
* `New.Variety.ResiduePlace.placeSpace`: the space of places `W`.
* `New.Variety.ResiduePlace.exists_isLocalHom_eq_projHom_comp`: a point of `W` in a local ring comes
  from one place.
* `New.Variety.ResiduePlace.isProperOver_placeSpace`: the space of places is proper over `D`.

Notions from other files:
* `New.Variety.reprBy D`: the functor `Hom(D, −)` represented by `D`.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

noncomputable section

open _root_.Pi _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.IsLocalRing _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.IsLocalRing.ResidueField _root_.Ideal.ResidueField _root_.Set _root_.algebraMap

namespace New.Variety

variable {Z : CommRingCat ⥤ Type 1} {D P C C' : CommRingCat} (α : D ⟶ P) {s : Z ⟶ reprBy D}
  {F : Type} [Field.{0} F]

/-! ### Proper functors -/

namespace ResiduePlace

variable {α} (s) (f : prodValuationRing α ⟶ C) (t : P) (j : ResiduePlace α)

/-- For `ξ ∈ Z(P)`: a point of `Z` over the product of the valuation rings of all places that agrees
with `ξ` over the product of the residue fields. It comes with three facts: `Z` is proper over `D`,
`P` is absolutely flat, and all residue fields of `P` are algebraically closed. -/
structure ValuativeLift (ξ : Z P) where
  /-- A point of `Z` over the product of the valuation rings of all places. -/
  point : Z (prodValuationRing (baseRingMap s ξ))
  /-- Over the product `∏ⱼ κ(j.prime)` of residue fields, indexed by the places `j`, the point
  agrees with `ξ`; the map on the right is the algebra map `P → ∏ⱼ κ(j.prime)`,
  `t ↦ (t mod j.prime)_j`. -/
  map_point_eq : Z.map toFieldProd point = Z.map (ofHom (algebraMap ..)) ξ
  /-- `Z` is proper over `D`. -/
  isProperOver : IsProperOver s
  /-- Each `a ∈ P` satisfies `y * a * a = a` for some `y ∈ P`. -/
  absolutely_flat (a : P) : ∃ y : P, y * a * a = a
  /-- Every residue field of `P` is algebraically closed. -/
  isAlgClosed_residueField (q : Ideal P) [q.IsPrime] : IsAlgClosed q.ResidueField

variable {f t s} {ξ : Z P} (z : ValuativeLift s ξ)

/-! ### The space of places and its loci -/

/-- The space of places of a valuative lift `z` of `ξ ∈ Z(P)`. With `T` the product
`prodValuationRing (baseRingMap s ξ)` of the valuation rings of all places, its points over `C` are
classes of maps `f : T ⟶ C`. Two maps are identified when they send the point of `z` to the same
point of `Z(C)` and give the same ratios `f (numerator t) : f (denominator t)` for all `t ∈ P`. -/
def placeSpace : PointFunctor where
  obj C := ULift <| Quotient
    { r (f g : prodValuationRing (baseRingMap s ξ) ⟶ C) :=
        Z.map f z.point = Z.map g z.point ∧
        ∀ t : P, f (numerator t) * g (denominator t) = g (numerator t) * f (denominator t)
      iseqv := by
        -- transitivity: the middle pair can be cancelled because it is coprime
        constructor <;> intros <;> grind [!isCoprime_denominator_numerator, IsCoprime] }
  map k := ↾fun x ↦ ULift.up (x.1.map' (· ≫ k) (by simp_all [← map_mul]))
  map_id C := by
    ext ⟨⟨f⟩⟩
    rfl
  map_comp k k' := by
    ext ⟨⟨f⟩⟩
    rfl

/-- The map from the space of places of `z` to `Z` that sends the class of `f` to `f z ∈ Z(C)`. -/
def placeSpaceMap : placeSpace z ⟶ Z where
  app _ := ↾fun x ↦ x.1.lift (fun f ↦ Z.map f z.point) fun _ _ ↦ And.left
  naturality _ _ _ := by
    ext ⟨⟨f⟩⟩
    apply Z.map_comp_apply

variable {z} {R : Type} [CommRing R] [IsLocalRing R] {q : Ideal P} [M : q.IsMaximal]
  (x : placeSpace z C)

/-- For a point `x` of the space of places over `C`, the subring of `P × C` of pairs `(t, c)` such
that `x` gives `t` the finite value `c`. For any representative `f` of `x`, these are the pairs of
`New.Variety.ResiduePlace.fractionGraph f`, that is, `f (numerator t) = f (denominator t) * c`. This
does not depend on the choice of `f`. -/
def placeGraph : Subring (P × C) :=
  x.1.lift fractionGraph (by
    -- equal values give the same graph, by `mem_fractionGraph` and coprimality
    rintro _ _ ⟨⟩
    grind +extAll [mem_fractionGraph, isCoprime_denominator_numerator, IsCoprime])

/-- If `x` gives `t` the value `c`, then the image of `x` under `k : C ⟶ C'` gives `t` the value
`k c`. -/
lemma placeGraph_map {k : C ⟶ C'} {c : C} :
    ∀ {x : (placeSpace z).obj C}, (t, c) ∈ placeGraph x →
      (t, k c) ∈ placeGraph ((placeSpace z).map k x) := by
  rintro ⟨⟨f⟩⟩ (h_mem : (t, c) ∈ fractionGraph f)
  -- apply `k` to the equation of `mem_fractionGraph`
  change (t, k c) ∈ fractionGraph (f ≫ k)
  simp [mem_fractionGraph, mem_fractionGraph.mp h_mem]

variable (z) (J : Ideal D) (B : Subring q.ResidueField)

/-- For an ideal I of P, the subfunctor of the space of places W of points that give every t ∈ I
the value 0. -/
def killingPlaces (I : Ideal P) : Subfunctor (placeSpace z) where
  obj _ := {x | ∀ t ∈ I, (t, 0) ∈ placeGraph x}
  map k x hx t ht := by simpa using placeGraph_map (k := k) (hx t ht)

/-- For a maximal ideal q of P and a place y killing q, the subring of κ(q) = P/q formed by the
images of the t ∈ P finite at y, that is, of those `t` with a value at `y`: some
`(t, c) ∈ placeGraph y`. -/
def finiteValueSubring (y : killingPlaces z q C) : Subring q.ResidueField :=
  (((algebraMap P q.ResidueField).comp (fst P C)).domRestrict (placeGraph y.val)).range

/-- For an ideal J of D and a subring B of κ(q), the subfunctor of places vanishing on q that
are finite on B and whose structure map from D kills J. -/
def placesFiniteOn : Subfunctor (killingPlaces z q).toFunctor :=
  zeroPoints ((killingPlaces z q).ι ≫ placeSpaceMap z ≫ s) J ⊓
    { obj _ := {y | B ≤ finiteValueSubring z y}
      map k y hy u hb := by
        -- if `u` is the residue of `t` and `t` has the value `c`, then it now has the value `k c`
        obtain ⟨⟨⟨t, c⟩, htc⟩, ht⟩ := hy hb
        exact ⟨⟨(t, k c), placeGraph_map htc⟩, ht⟩ }

variable {z J B x}

/-- A point `x` of the space of places gives an element `t ∈ P` at most one finite value: if
`(t, c)` and `(t, d)` both lie in `New.Variety.ResiduePlace.placeGraph x`, then `c = d`. -/
lemma placeGraph_unique {c d : C} (hc : (t, c) ∈ placeGraph x) (hd : (t, d) ∈ placeGraph x) :
    c = d := by
  obtain ⟨⟨f⟩⟩ := x
  -- `f (denominator t)` divides `f (numerator t)` and is coprime to it, so it is a unit and cancels
  have hc_eq : f (numerator t) = f (denominator t) * c := mem_fractionGraph.mp hc
  have h_unit : IsUnit (f (denominator t)) :=
    (isCoprime_denominator_numerator f t).isUnit_of_dvd ⟨c, hc_eq⟩
  exact h_unit.mul_left_cancel (hc_eq.symm.trans (mem_fractionGraph.mp hd))

/-- Let `q` be a maximal ideal of `P` and let the class of `f : prodValuationRing → C` be a place
that kills `q`. Then the place is finite at the residue of `t ∈ P` in `κ(q)` iff `f (denominator t)`
is a unit. -/
lemma mem_finiteValueSubring_iff {f : prodValuationRing (baseRingMap s ξ) ⟶ C}
    (h_kill : { down := ⟦f⟧ } ∈ (killingPlaces z q).obj C) :
    ↑t ∈ finiteValueSubring z (⟨⟨⟦f⟧⟩, h_kill⟩ : killingPlaces z q C) ↔
      IsUnit (f (denominator t)) := by
  refine ⟨?_, fun h_unit ↦ ?_⟩
  · -- some `u ≡ t` mod `q` has a value `c`; as the place kills `t - u`, `t` has the value `c` too
    rintro ⟨⟨⟨u, c⟩, huc⟩, hu⟩
    have h_diff : t - u ∈ q := by simp_all [← algebraMap_residueField_eq_zero]
    have h_sum : (u, c) + (t - u, 0) ∈ fractionGraph f := add_mem huc (h_kill _ h_diff)
    have h_mem : (t, c) ∈ fractionGraph f := by simpa using h_sum
    exact (isCoprime_denominator_numerator f t).isUnit_of_dvd ⟨c, mem_fractionGraph.mp h_mem⟩
  · obtain ⟨c, hc⟩ : f (denominator t) ∣ f (numerator t) := h_unit.dvd
    exact ⟨⟨(t, c), mem_fractionGraph.mpr hc⟩, rfl⟩

/-- A point that factors through the place `j` kills the prime of `j`. -/
lemma projHom_mem_killingPlaces {Z : CommRingCat ⥤ Type 1} {D P C : CommRingCat}
    {s : Z ⟶ reprBy D} {ξ : Z P} {z : ValuativeLift s ξ} (j : ResiduePlace (baseRingMap s ξ))
    (φ : of j.valuationSubring ⟶ C) :
    ⟨⟦projHom j ≫ φ⟧⟩ ∈ killingPlaces z j.prime.asIdeal C := by
  intro t ht
  -- `t` is zero in the residue field of `j`, hence so is `j.numerator t`
  have h_num : j.numerator t = 0 := by
    simp [Subtype.ext_iff, numerator, algebraMap_residueField_eq_zero.mpr ht]
  exact mem_fractionGraph.mpr (by simp [h_num])

/-- For `d ∈ D`, the point `x` of the space of places gives the image `baseRingMap s ξ d` of `d` in
`P` the value `baseRingMap (placeSpaceMap z ≫ s) x d`, the image of `d` under the structure map
of `x`. -/
lemma baseRingMap_mem_placeGraph {Z : CommRingCat ⥤ Type 1} {D P C : CommRingCat}
    {s : Z ⟶ reprBy D} {ξ : Z P} {z : ValuativeLift s ξ} {x : placeSpace z C} (d : D) :
    (baseRingMap s ξ d, baseRingMap (placeSpaceMap z ≫ s) x d) ∈ placeGraph x := by
  obtain ⟨⟨f⟩⟩ := x
  -- `baseRingMap s z.point d` lifts both components: the first by `z.map_point_eq`, the second by
  -- `baseRingMap_map`
  refine ⟨1, one_mem _, baseRingMap s z.point d, Prod.ext ?_ ?_⟩
  · simpa using congrArg (baseRingMap s · d) z.map_point_eq
  · change f (baseRingMap s z.point d) = 1 * baseRingMap s (Z.map f z.point) d
    simp

/-! ### Points in local rings, and properness -/

end ResiduePlace

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.PointsOfProperSchemes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperOfHasProjEmbedding _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Functors of points of proper schemes: closed loci, atlases and descent of relations

Schemes over `Spec R` are studied through their functors of points. The functor of points of a
proper scheme is proper and separated. On comparable rings (`New.Variety.IsComparableRing`), its
points all come from one affine scheme. If the scheme is smooth of relative dimension `d` after base
change to `k`, it also has an étale atlas.

## Main definitions and results

* `New.Variety.exists_ideal_le_ker_iff_factors`: for a closed immersion `i : Z ⟶ X` and a point `a`
  of `X` with values in `S`, one ideal `I` of `S` describes the ring maps `γ : S →+* B` along which
  `a` lands in `Z`, namely those that kill `I`. It is finitely generated if `i` is of finite
  presentation.
* `New.Variety.exists_locallyOfFiniteType_forall_factors`: a proper scheme `X` over `Spec R`
  receives a morphism `Spec T ⟶ X` from one affine scheme, locally of finite type, through which
  every point with values in a comparable ring (`New.Variety.IsComparableRing`) factors.
* `New.Variety.isProperOver_pointsToBase`: the functor of points of `X` over `R` satisfies
  `New.Variety.IsProperOver`.
* `New.Variety.isSeparatedFunctor_algPointsOf`: for an `R`-algebra `k` and a proper scheme `W` over
  `Spec R`, the points of `W` with values in `k`-algebras form a separated functor
  (`New.Variety.IsSeparatedFunctor`).
* `New.Variety.hasAtlas_algPointsOf`: if moreover `W` is smooth of relative dimension `d` after base
  change to `k`, the functor has an atlas of dimension `d`.
* `New.Variety.isAffinelyCovered_algPointsOf`: on rings satisfying `New.Variety.IsComparableRing`,
  one affine scheme surjects onto the points of a proper `W`.
* `New.Variety.exists_hom_of_rel` builds a homomorphism A → B of commutative group objects over S
  from a homomorphism f : W → B and a relation between T-points of W and of A. The relation is
  stable under pull-back and subtraction, compatible with f, and defined on an fpqc cover of A.

Notions from other files:
* `New.Variety.IsComparableRing`, applied to the identity map of a ring: for any a, b in the ring
  there is an idempotent e with a ∣ e * b and b ∣ (1 - e) * a.
* `New.Variety.pointsToBase`: For a morphism s: X → Spec R, the map from the functor of points of X
  to the functor A ↦ Hom(R, A) that sends x ∈ X(A) to the ring map R → A of s∘x.
* `New.Variety.HasAtlas`: X is separated and has finitely many charts, each with exactly d étale
  coordinates, that contain every field-valued point.
* `New.Variety.IsOpenSubfunctor`: V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A
  such that, for φ: A → B, φ(x) ∈ V(B) iff φ(I)B = B.
* `New.IsAdditive`: The morphism f : A → B of commutative group objects is a homomorphism: composing
  with f is additive on U-points for every U.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.PadicComparison.HodgeTate.PeriodMap` for
sources.
-/

/-! ## Morphisms of spectra over a base and algebra maps -/

/-! ## The ideal cutting out the locus of a closed subscheme -/

section FactorisationIdeal

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Ideal.Quotient _root_.CategoryTheory.Limits.pullback _root_.CommRingCat _root_.AlgebraicGeometry.Spec _root_.RingHom

namespace New.Variety

/-- A ring map `γ : S →+* B` kills the ideal `I` if and only if `Spec γ` factors through
`Spec (S ⧸ I) ⟶ Spec S`. -/
lemma le_ker_iff_factors {S B : Type} [CommRing S] [CommRing B] {I : Ideal S} {γ : S →+* B} :
    I ≤ ker γ ↔ ∃ l : Spec (of B) ⟶ Spec (of (S ⧸ I)),
      l ≫ specMap (Ideal.Quotient.mk I) = specMap γ := by
  refine ⟨fun hI ↦ ⟨specMap (lift I γ hI), (map_comp ..).symm⟩, ?_⟩
  rintro ⟨l, hl⟩ x hx
  -- On rings, `γ` factors through `S ⧸ I`, where `x` is zero.
  have h_factor : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ preimage l = CommRingCat.ofHom γ :=
    map_inj.1 (by simpa using hl)
  simpa [eq_zero_iff_mem.2 hx] using (ConcreteCategory.congr_hom h_factor x).symm

/-- For a closed immersion i: Z → X and a: Spec S → X, there is an ideal I of S, finitely
generated if i is of finite presentation, such that a∘Spec γ factors through Z exactly when
γ: S → B kills I. -/
lemma exists_ideal_le_ker_iff_factors {S : Type} [CommRing S] {X Z : Scheme} (i : Z ⟶ X)
    [IsClosedImmersion i] (a : Spec (of S) ⟶ X) :
    ∃ I : Ideal S,
      -- (a) finite generation
      (LocallyOfFinitePresentation i → I.FG) ∧
      -- (b) the ring maps along which `a` lands in `Z` are those that kill `I`
      ∀ ⦃B : Type⦄ [CommRing B] (γ : S →+* B),
        I ≤ ker γ ↔ ∃ l : Spec (of B) ⟶ Z, l ≫ i = Spec.map (ofHom γ) ≫ a := by
  -- The pull-back of `i` along `a` is a closed subscheme of `Spec S`, so it is `Spec (S ⧸ I)`.
  obtain ⟨I, e, he⟩ : ∃ (I : Ideal S) (e : Limits.pullback i a ≅ Spec (of (S ⧸ I))),
      snd i a = e.hom ≫ Spec.map (ofHom (mk I)) :=
    (IsClosedImmersion.Spec_iff (f := snd i a)).1 inferInstance
  refine ⟨I, fun _ ↦ ?_, fun B _ γ ↦ le_ker_iff_factors.trans ⟨?_, ?_⟩⟩
  · -- `S ⧸ I` is of finite presentation over `S`, so the kernel `I` is finitely generated.
    have h_scheme : LocallyOfFinitePresentation (map (ofHom (mk I))) := by
      rw [← e.inv_comp_eq.2 he]
      infer_instance
    have : Algebra.FinitePresentation S (S ⧸ I) := HasRingHomProperty.Spec_iff.1 h_scheme
    simpa using Algebra.FinitePresentation.ker_fG_of_surjective (mkₐ S I) mk_surjective
  · -- A map to `Spec (S ⧸ I)` composes with the first projection of the pull-back.
    rintro ⟨l, hl⟩
    exact ⟨l ≫ e.inv ≫ fst i a, by grind [condition]⟩
  · -- A map to `Z` that lifts `Spec γ ≫ a` gives a map to the pull-back, which is `Spec (S ⧸ I)`.
    rintro ⟨l, hl⟩
    exact ⟨lift l _ hl ≫ e.hom, by grind [lift_snd]⟩

end New.Variety

end FactorisationIdeal

/-! ## Properness of the functor of points of a proper scheme -/

section ProperSchemes

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.CommRingCat _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Limits.terminal _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.TopologicalSpace _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.Set _root_.CategoryTheory.Limits.Cofan.IsColimit _root_.AlgebraicGeometry.IsOpenImmersion _root_.Fintype _root_.CategoryTheory.prod _root_.CategoryTheory.Limits.prod

variable {X : Scheme} {R : CommRingCat} (s : X ⟶ Spec R)

/-- If X is proper over Spec R, there is a morphism a: Spec T → X, locally of finite type, through
which every morphism Spec O → X factors, for all rings O whose identity map satisfies
`New.Variety.IsComparableRing`: any two elements are comparable for divisibility after a partition
by an idempotent. -/
lemma New.Variety.exists_locallyOfFiniteType_forall_factors [IsProper s] :
    ∃ (T : CommRingCat) (a : Spec T ⟶ X),
      LocallyOfFiniteType a ∧
      ∀ O : CommRingCat,
        IsComparableRing (id : O → O) →
          ∀ z : Spec O ⟶ X, ∃ u : T ⟶ O, Spec.map u ≫ a = z := by
  -- Take the disjoint union of a finite affine open cover `𝒰` of `X`. Partition `Spec O` into
  -- finitely many clopen pieces, each sent by the `O`-valued point `z` into one member of `𝒰`.
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  let 𝒰 : X.OpenCover := X.affineCover.finiteSubcover
  have : LocallyOfFiniteType (Sigma.desc 𝒰.f) :=
    HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc inferInstance
  refine ⟨_, inv (toSpecΓ _) ≫ Sigma.desc 𝒰.f, locallyOfFiniteType_comp ..,
    fun O h_comparable z ↦ ?_⟩
  -- Around each prime `x` there is such a clopen piece: take a maximal ideal `m ⊇ x`, a basic open
  -- `D(g) ∋ m` sent into one member, and an idempotent `e ∉ m` divisible by `g` (this is where
  -- `h_comparable` is used). The clopen set `D(e)` contains `x` and lies in `D(g)`.
  have h_local (x : Spec O) :
      ∃ (C : Clopens (Spec O)) (i : 𝒰.I₀), x ∈ C ∧ ∀ y ∈ C, z y ∈ range (𝒰.f i) := by
    obtain ⟨m, hm, hxm⟩ := exists_le_maximal x.asIdeal x.isPrime.ne_top
    obtain ⟨j, hj⟩ : ∃ j : 𝒰.I₀, z ⟨m, hm.isPrime⟩ ∈ range (𝒰.f j) := ⟨_, 𝒰.covers _⟩
    obtain ⟨_, ⟨g, rfl⟩, hg, hg_sub⟩ := isTopologicalBasis_basic_opens.isOpen_iff.1
      (z ⁻¹ᵁ Hom.opensRange (𝒰.f j)).isOpen ⟨m, hm.isPrime⟩ hj
    obtain ⟨e, hem, he, hge⟩ := exists_dvd_idempotent_of_notMem h_comparable hm hg
    refine ⟨isIdempotentElemEquivClopens ⟨e, he⟩, j, fun hex ↦ hem (hxm hex), fun y hy ↦ ?_⟩
    exact hg_sub fun hgy ↦ hy (mem_of_dvd _ hge hgy)
  choose C i mem_C hC using h_local
  -- Finitely many pieces cover; shrink them to be disjoint, so that `Spec O` is their coproduct.
  obtain ⟨t, ht⟩ := finite_cover_nhds fun x ↦ (C x).isOpen.mem_nhds (mem_C x)
  obtain ⟨D, hD_le, hD_sup, hD_disj⟩ := exists_disjointed_le fun x : t ↦ C x
  have hD_cover : ⨆ x : t, Scheme.Hom.opensRange (Opens.ι (D x).toOpens) = ⊤ := by
    simp_all [Clopens.ext_iff, iUnion_subtype]
  obtain ⟨c⟩ : Nonempty (IsColimit (Cofan.mk (Spec O) fun x ↦ Opens.ι (D x).toOpens)) :=
    nonempty_isColimit_cofanMk_of _ hD_cover (hD_disj.mono (by simp [← Opens.coe_disjoint]))
  -- Lift `z` on each piece and glue along the coproduct `c`; equality is checked piece by piece.
  let piece (x : t) : Opens.toScheme (D x).toOpens ⟶ 𝒰.X (i x) :=
    lift (𝒰.f (i x)) (Opens.ι _ ≫ z) (range_subset_iff.2 fun y ↦ hC x y.1 (hD_le x y.2))
  let glued : Spec O ⟶ ∐ 𝒰.X := desc c fun x ↦ piece x ≫ Sigma.ι 𝒰.X (i x)
  have h_glued : glued ≫ Sigma.desc 𝒰.f = z := by
    refine hom_ext c _ _ fun x ↦ ?_
    -- On `D x` the glued map is `piece x`, and this lifts `z` to the member `i x` of the cover.
    have h_piece : Cofan.inj (Cofan.mk (Spec O) fun x ↦ Opens.ι (D x).toOpens) x ≫ glued =
        piece x ≫ Sigma.ι 𝒰.X (i x) := by
      simp [glued, -cofan_mk_inj]
    rw [reassoc_of% h_piece]
    simp [piece]
  exact ⟨preimage (glued ≫ toSpecΓ _), by simpa using h_glued⟩

end ProperSchemes

/-!
## Separatedness, affine covers and étale atlases for points

The passage from schemes to functors of points: for a scheme `W` over `Spec R` and an `R`-algebra
`k`, `New.Variety.algPointsOf k R W` sends a `k`-algebra `A` to `W(A)`.

* `New.Variety.isOpenSubfunctor_of_landsIn`: the points that land in an open subset form an open
  subfunctor.
-/

/-!
## Homomorphisms from relations total on an fpqc cover

`New.Variety.exists_hom_of_rel` uses that representable functors are sheaves for the fpqc topology.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.ProperFunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local-to-global principle, density criteria and proper functors for cohomology on test rings

This file studies the cohomology `Hⁿ(Y) = Extⁿ(ℤ[Y], F)` of set-valued functors `Y` on rings,
computed on test rings, with `F = New.Variety.locConstCoeff Λ` the locally constant `Λ`-valued
functions. Two criteria for density, for affine maps and for finitely many affine subfunctors, are
tested on points in valuation rings of algebraically closed fields.

## Main definitions and results

* `New.Variety.IsTestCohomEquiv.of_connected`: the local-to-global principle. A map
  `u : X ⟶ Y` that induces isomorphisms on cohomology (`New.Variety.IsTestCohomEquiv`) over every
  connected piece of `Y` induces them over `Y`. This needs `X` and `Y` cohomologically continuous
  (`New.Variety.IsCohomContinuous`). The pieces are loci `U a` of a zero-locus family `U` with
  `U (span {e}) ⊔ U (span {1 - e})` dense for every idempotent `e`.
* `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts`: an affine map that is onto on such points
  has dense image.
* `New.Variety.IsCohomDense.of_affine_cover`: `U` is dense if each such point lies in one of
  finitely many affine subfunctors whose points in test rings belong to `U`.
* `New.Variety.IsProperOver.hasCohomDenseImage_of_surjective`: a map of proper functors, onto on
  geometric points, has dense image (`New.Variety.IsCohomDense`) for locally constant coefficients
  `New.Variety.locConstCoeff Λ`.
* A density criterion for finitely many maps `P i : Y ⟶ Z` into a proper functor:
  `New.Variety.IsProperOver.isCohomDense_of_coincidences`. It is
  `New.Variety.IsCohomDense.of_affine_cover` for the closed loci on which prescribed pairs of the
  maps agree.
* `New.Variety.ellAdicCohom.transfer`: let `c : W ⟶ Y` be a Galois covering of proper schemes with
  finite group `Δ`. Then the `ℓ`-adic cohomology of `Y` embeds in that of `W` and reaches all
  `Δ`-invariant classes.

Notions from other files:
* `New.Variety.IsRelAffine`: The property of a map X → Y of set-valued functors on rings that its
  pull-back along every point h_A → Y is representable, of the form h_B → h_A.
* `New.Variety.IsCohomDense`: The subfunctor U of Y is dense for F: for every point h_A → Y, the
  inclusion of the preimage of U in h_A is an equivalence for F.
* `New.Variety.reprBy`: The functor h_A = Hom(A,−) represented by the object A.
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.IsProperOver`: The functor Z on rings is proper over D: its diagonal is closed, and
  it satisfies a valuative criterion for valuation rings of algebraically closed fields.
* `New.Variety.locConstCoeff`: For an abelian group Λ, the coefficient functor on test rings sending
  A to the group of locally constant functions Spec A → Λ.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.Cohomology.ProperBaseChange.Theorem` for
sources.
-/

/-!
## Zorn's lemma, Mayer–Vietoris and reduction to connected pieces

The local-to-global principle is proved by Zorn's lemma over the ideals of a ring `R` and by
Mayer–Vietoris for subfunctors `U, V ≤ W` of a set-valued functor `Y` with `U ⊔ V` dense in `W`.
Here `U.whisker testIncl` is `U` restricted to test rings, `homOfLe h` is the inclusion map given
by `h : U ≤ W`, and `TestCohomology.map Λ f n` is the pull-back `Hⁿ(W) → Hⁿ(U)` along `f`.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.LongExactSeq

variable {Λ : Ab.{0}} {R : Type} [CommRing R] {X Y : PointFunctor} {U V W : Subfunctor Y}

/-- If the inclusion of the subfunctor `U` into `Y` is relatively affine (`New.Variety.IsRelAffine`:
its pull-back along every point is representable), so is the inclusion of its preimage under any
`f : X ⟶ Y`. -/
lemma IsRelAffine.preimage (h : IsRelAffine U.ι) (f : X ⟶ Y) : IsRelAffine (U.preimage f).ι := by
  -- the preimage of `U` is its pull-back along `f`
  refine h.baseChange (?_ : IsPullback (fromPreimage U f) (U.preimage f).ι U.ι f)
  rw [isPullback_iff]
  aesop (add simp [ExistsUnique, toFunctor])

/-- Pull-back along `(f, -g) : M ⟶ N ⊞ N'` sends the class with components `x`, `y` to
`f^* x - g^* y`. -/
lemma map_biprod_lift_neg_biprodAddEquiv_symm {F M N N' : AbFunctor TestRing} (f : M ⟶ N)
    (g : M ⟶ N') {n : ℕ} (x : H N F n) (y : H N' F n) :
    H.map F (Limits.biprod.lift f (-g)) n (biprodAddEquiv.symm (x, y)) =
      H.map F f n x - H.map F g n y := by
  simp [biprodAddEquiv, H.map, sub_eq_add_neg]

/-- Downward induction by Zorn's lemma. Let `P` be a property of the elements above `a`. If every
nonempty chain of counterexamples has an upper bound that is a counterexample, and `P` holds at `m`
as soon as it holds strictly above `m`, then `P` holds everywhere above `a`. -/
lemma forall_gt_of_chain_counterexample {α : Type*} [PartialOrder α] {a : α}
    {P : ∀ b : α, a < b → Prop}
    (h_chain : ∀ c : Set α,
      (∀ b ∈ c, ∃ h : a < b, ¬P b h) →
      IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (m : α) (h : a < m), ¬P m h ∧ ∀ b ∈ c, b ≤ m)
    (h_step : ∀ (m : α) (h : a < m), (∀ (b : α) (hb : m < b), P b (h.trans hb)) → P m h) (b : α)
    (hb : a < b) :
    P b hb := by
  by_contra h_fail
  -- A maximal counterexample `m` contradicts `h_step`.
  obtain ⟨m, -, h_max⟩ : ∃ m : α, b ≤ m ∧ Maximal (· ∈ {b : α | ∃ h : a < b, ¬P b h}) m := by
    refine zorn_le_nonempty₀ _ (fun c hc_sub hc_chain z hz ↦ ?_) b ⟨hb, h_fail⟩
    obtain ⟨ub, ha_ub, hub_fail, h_le_ub⟩ := h_chain c hc_sub hc_chain ⟨z, hz⟩
    exact ⟨ub, ⟨ha_ub, hub_fail⟩, h_le_ub⟩
  obtain ⟨ha_m, hm_fail⟩ := h_max.prop
  refine hm_fail (h_step m ha_m fun d hd ↦ ?_)
  by_contra hd_fail
  exact h_max.not_gt ⟨ha_m.trans hd, hd_fail⟩ hd

/-- Downward induction, injective half. Let `π` be a natural map (`h_nat`) between functors `G`, `K`
from a partial order `α` to abelian groups, such that every nonempty directed subset has a cocone
whose images under `G` and `K` are filtered colimits (`h_colim`). If each element of the kernel of
any `π a` that dies at all `b > a` is zero (`h_step`), then `π a` is injective. -/
lemma injective_of_isFilteredColimit_of_map_eq_zero {α : Type} [PartialOrder α]
    {G K : α ⥤ Ab} {π : ∀ a : α, G.obj a →+ K.obj a}
    (h_nat : ∀ {a b : α} (f : a ⟶ b) (x : G.obj a), K.map f (π a x) = π b (G.map f x))
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Limits.Cocone (Subtype.mono_coe fun a : α ↦ a ∈ c).functor,
        IsFilteredColimit (G.mapCocone m) ∧ IsFilteredColimit (K.mapCocone m))
    (h_step : ∀ (a : α) (x : G.obj a), π a x = 0 →
      (∀ (b : α) (hab : a < b), G.map hab.le.hom x = 0) → x = 0)
    (a : α) :
    Injective (π a) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ h_step a x hx ?_
  -- Downward induction: a chain of indices at which `x` survives is bounded by the vertex of a
  -- colimit cocone, and `x` survives there too.
  refine forall_gt_of_chain_counterexample (P := fun b hab ↦ G.map hab.le.hom x = 0) ?_ ?_
  · intro c hc_sub h_chain ⟨z, hz⟩
    have hc_directed : IsDirectedOrder c := ⟨h_chain.directed⟩
    have hc_nonempty : Nonempty c := ⟨⟨z, hz⟩⟩
    -- `hG_ker`: an element that maps to `0` at the vertex dies at a later member of `c`
    obtain ⟨t, ⟨hG_ker, -⟩, -⟩ := h_colim (c := c)
    obtain ⟨haz, -⟩ := hc_sub z hz
    have h_le_vertex : ∀ b ∈ c, b ≤ t.pt := fun b hb ↦ leOfHom (t.ι.app ⟨b, hb⟩)
    refine ⟨t.pt, haz.trans_le (h_le_vertex z hz), fun h_zero ↦ ?_, h_le_vertex⟩
    -- if `x` dies at the vertex, it dies at some member `b` of the chain
    have h_zero_vertex : (G.mapCocone t).ι.app ⟨z, hz⟩ (G.map haz.le.hom x) = 0 :=
      (G.map_comp_apply haz.le.hom (t.ι.app ⟨z, hz⟩) x).symm.trans h_zero
    obtain ⟨b, f, hb⟩ := hG_ker ⟨z, hz⟩ (G.map haz.le.hom x) h_zero_vertex
    obtain ⟨hab, hb_survives⟩ := hc_sub b b.property
    exact hb_survives ((G.map_comp_apply haz.le.hom (homOfLE (leOfHom f)) x).trans hb)
  · -- if `x` dies at every `b > m`, its image at `m` is in the kernel of `π m` and dies above `m`
    intro m ham hm
    refine h_step m (G.map ham.le.hom x) (by rw [← h_nat, hx, map_zero]) fun b hb ↦ ?_
    rw [← G.map_comp_apply]
    exact hm b hb

/-- Downward induction, surjective half. Let `G, K : α ⥤ Ab` be functors on a partial order `α`,
with homomorphisms `π a : G a → K a` natural in `a` (`h_nat`). Suppose that every nonempty directed
subset of `α` has a cocone in `α` that both `G` and `K` send to filtered colimits in the elementwise
sense, where every element of the vertex comes from some stage and an element vanishing in the
vertex already vanishes at a later stage (`h_colim`). If every `y ∈ K a` whose images in `K b` lift
along `π b` for all `b > a` itself lifts along `π a` (`h_step`), then `π a` is surjective. -/
lemma surjective_of_isFilteredColimit_of_exists_lift {α : Type} [PartialOrder α]
    {G K : α ⥤ Ab} {π : ∀ a : α, G.obj a →+ K.obj a}
    (h_nat : ∀ {a b : α} (f : a ⟶ b) (x : G.obj a), K.map f (π a x) = π b (G.map f x))
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Limits.Cocone (Subtype.mono_coe fun a : α ↦ a ∈ c).functor,
        IsFilteredColimit (G.mapCocone m) ∧ IsFilteredColimit (K.mapCocone m))
    (h_step : ∀ (a : α) (y : K.obj a),
      (∀ (b : α) (hab : a < b), ∃ x : G.obj b, π b x = K.map hab.le.hom y) →
      ∃ x : G.obj a, π a x = y)
    (a : α) :
    Surjective (π a) := by
  refine fun y ↦ h_step a y ?_
  -- Downward induction: a chain of indices at which the image of `y` has no lift is bounded by
  -- the vertex of a colimit cocone, and it has no lift there either.
  refine forall_gt_of_chain_counterexample
    (P := fun b hab ↦ ∃ x : G.obj b, π b x = K.map hab.le.hom y) ?_ ?_
  · intro c hc_sub h_chain ⟨z, hz⟩
    have hc_directed : IsDirectedOrder c := ⟨h_chain.directed⟩
    have hc_nonempty : Nonempty c := ⟨⟨z, hz⟩⟩
    -- `hG_surj`: every element at the vertex comes from a member of `c`; `hK_ker`: an element
    -- that maps to `0` at the vertex dies at a later member of `c`
    obtain ⟨t, ⟨-, hG_surj⟩, ⟨hK_ker, -⟩⟩ := h_colim (c := c)
    obtain ⟨haz, -⟩ := hc_sub z hz
    have h_le_vertex : ∀ b ∈ c, b ≤ t.pt := fun b hb ↦ leOfHom (t.ι.app ⟨b, hb⟩)
    refine ⟨t.pt, haz.trans_le (h_le_vertex z hz), ?_, h_le_vertex⟩
    -- A lift `x₀` at the vertex comes from some `x` at a member `b` of the chain. The difference
    -- of `π b x` and the image of `y` dies at the vertex, so at a later member `d`.
    rintro ⟨x₀, hx₀⟩
    obtain ⟨b, x, rfl⟩ := hG_surj x₀
    obtain ⟨hab, -⟩ := hc_sub b b.property
    have h_diff_vertex : (K.mapCocone t).ι.app b (π b x - K.map hab.le.hom y) = 0 := by
      change K.map (homOfLE (h_le_vertex b b.property)) (π b x - K.map hab.le.hom y) = 0
      rw [map_sub, ← K.map_comp_apply, sub_eq_zero]
      exact (h_nat _ x).trans hx₀
    obtain ⟨d, f, hd⟩ := hK_ker b (π b x - K.map hab.le.hom y) h_diff_vertex
    obtain ⟨had, hd_no_lift⟩ := hc_sub d d.property
    have h_bd : (b : α) ≤ d := leOfHom f
    have h_diff_d : K.map (homOfLE h_bd) (π b x - K.map hab.le.hom y) = 0 := hd
    rw [map_sub, ← K.map_comp_apply, sub_eq_zero] at h_diff_d
    exact hd_no_lift ⟨G.map (homOfLE h_bd) x, (h_nat _ x).symm.trans h_diff_d⟩
  · -- if the images of `y` lift at every `b > m`, the image of `y` at `m` satisfies `h_step`
    refine fun m ham hm ↦ h_step m (K.map ham.le.hom y) fun b hb ↦ ?_
    rw [← K.map_comp_apply]
    exact hm b hb

/-- The subfunctors `U a ⊆ Y`, for ideals `a` of `R`, behave like the zero loci `V(a)` of the
ideals in `Spec R`. -/
structure IsZeroLocusFamily (U : Ideal R → Subfunctor Y) : Prop where
  /-- Each inclusion `U a ⊆ Y` is relatively affine. -/
  isRelAffine (a : Ideal R) : IsRelAffine (U a).ι
  /-- The zero locus of a sum of ideals is the intersection of their zero loci. -/
  mem_sSup_iff {A : CommRingCat} {x : Y.obj A} {c : Set (Ideal R)} :
    x ∈ (U (sSup c)).obj A ↔ ∀ a ∈ c, x ∈ (U a).obj A
  /-- The zero locus of the unit ideal has points only over the zero ring. -/
  subsingleton_of_mem_top {A : CommRingCat} {x : Y.obj A} (hx : x ∈ (U ⊤).obj A) : Subsingleton A

namespace IsZeroLocusFamily

variable {U : Ideal R → Subfunctor Y} {A : CommRingCat} {x : Y.obj A}

/-- Every point lies in the zero locus of the zero ideal. -/
lemma mem_bot (hU : IsZeroLocusFamily U) : x ∈ (U ⊥).obj A := by
  rw [← sSup_empty, hU.mem_sSup_iff]
  simp

/-- The zero locus of `a ⊔ b` is the intersection of the zero loci of `a` and `b`. -/
lemma mem_sup_iff (hU : IsZeroLocusFamily U) {a b : Ideal R} :
    x ∈ (U (a ⊔ b)).obj A ↔ x ∈ (U a).obj A ∧ x ∈ (U b).obj A := by
  rw [← sSup_pair, hU.mem_sSup_iff]
  simp

/-- Larger ideals have smaller zero loci. -/
lemma antitone (hU : IsZeroLocusFamily U) : Antitone U := by
  intro a b hab A x hx
  rw [← sup_eq_right.mpr hab] at hx
  exact (hU.mem_sup_iff.mp hx).left

/-- The preimages of the zero loci under `p : Z ⟶ Y` also shrink as the ideal grows. -/
lemma antitone_preimage (hU : IsZeroLocusFamily U) {Z : PointFunctor} (p : Z ⟶ Y) :
    Antitone fun a : Ideal R ↦ (U a).preimage p :=
  fun _ _ hab A _ hz ↦ hU.antitone hab A hz

/-- The zero loci of `(e)` and `(1 - e)` meet only over the zero ring. -/
lemma subsingleton_of_mem_span_of_mem_span_one_sub (hU : IsZeroLocusFamily U) {e : R}
    (hx : x ∈ (U (span {e})).obj A) (hx' : x ∈ (U (span {1 - e})).obj A) : Subsingleton A := by
  have h_top : span {e} ⊔ span {1 - e} = (⊤ : Ideal R) :=
    (sup_eq_top_iff_isCoprime e (1 - e)).2 ⟨1, 1, by simp⟩
  refine hU.subsingleton_of_mem_top (x := x) ?_
  rw [← h_top, hU.mem_sup_iff]
  exact ⟨hx, hx'⟩

end IsZeroLocusFamily

end New.Variety

/-!
## Density criteria tested on points in valuation rings

Each local ring of a test ring is a valuation ring of an algebraically closed field
(`New.Variety.IsTest.exists_valuationSubring_atPrime`). This is why it suffices to test the
criteria on points in such valuation rings.
-/

/-!
## Proper functors on rings: base change, dense images, continuity

Formal properties of proper functors on rings. `New.Variety.IsProperOver s`, for `s : Z ⟶ reprBy D`,
says that equality of two points is cut out by an ideal (`diagonal_closed`), and that one point of
`Z` specialises to every geometric point whose structure map lands in a valuation ring, through that
ring (`valuative_cover`).
-/

/-! ## Density of subfunctors holding the points that keep the coincidences at a geometric point -/

/-! ## Transfer for Galois coverings -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.LerayHirsch
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- For a linear map φ from families `I →₀ TotalH S G` to families `J →₀ TotalH N F`, commuting with
the truncations (below n with shifts d, below m with shifts b) `New.Variety.degreeTrunc`, its
restriction from families of total degree below n to families of total degree below m. -/
def truncMap {J b m φ} [DecidableEq J]
    (h : φ ∘ₗ degreeTrunc (A := A) (G := G) (S := S) (I := I) d n =
      degreeTrunc (A := C) (G := F) (S := N) (I := J) b m ∘ₗ φ) :
    (.of (degreeTrunc (A := A) (G := G) (S := S) (I := I) d n).range : Ab) →+
      (.of (degreeTrunc (A := C) (G := F) (S := N) (I := J) b m).range : Ab) :=
  -- `φ` sends `degreeTrunc d n w` to `degreeTrunc b m (φ w)`
  show (.of (degreeTrunc d n).range : Ab) →+ (.of (degreeTrunc b m).range : Ab) from
    (φ.restrict (by
      rintro _ ⟨w, rfl⟩
      exact ⟨φ w, congr($h w).symm⟩)).toAddMonoidHom

/-! ### Long exact sequences of truncated families -/

/-! ### Dévissage from representable functors -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.LineCharts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instGradedMonoidFinsuppProdNatMatrixPolySubmoduleNabla _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.New.Variety.IsAbsIntegrallyClosed end GRHReadable.New.Variety.IsAbsIntegrallyClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mayer–Vietoris for two charts of a line modulo an ideal

This file gives the commutative algebra behind a Mayer–Vietoris sequence of locally constant
`ZMod ℓ`-valued functions for two charts of a line. The setting is two charts `Spec B`, `Spec C`
over `A` with overlap `Spec D`, where `D = B[1 / t] = C[1 / s]`, `t * s = 1` in `D`, and `D` is
integral over `A[t, s]`. Everything is read modulo an ideal `I` of `A`. Under further hypotheses,
compatible clopens of the charts come from the base, and every locally constant function on the
overlap is a difference of functions from the charts.

## Main definitions and results

* `New.Variety.exists_eq_basicOpen_of_isClopen_of_preimage_eq`: compatible clopens of the charts
  come from `A`, assuming every pair in `B × C` agreeing in `D` comes from `A` (`hA_onto`) and `hI`.
* `New.Variety.exists_eq_locConstSpec_map_sub_map`: under further hypotheses (`A`, `D` domains; `ℓ`
  prime and a unit in `A`; `A`, `B`, `C` absolutely integrally closed; `hI`; `h_cases`), every
  locally constant `ZMod ℓ`-valued function on the overlap is a difference of functions from the
  charts.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosed`: A is absolutely integrally closed: every monic polynomial
  over A of positive degree has a root in A.
* `New.ThePrime`: `ThePrime ℓ` fixes the prime `ℓ` (it extends `Fact ℓ.Prime`).
* `New.Variety.locConstSpec`: For an abelian group Λ, the functor on commutative rings sending A to
  the group of locally constant functions Spec A → Λ; it sends a ring map to pull-back along the map
  of spectra.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

namespace New.Variety

open _root_.PrimeSpectrum _root_.Polynomial _root_.CommRingCat _root_.Ideal.Quotient _root_.IsLocalization _root_.IsLocalRing _root_.GRHReadable.New.Variety.IsAbsIntegrallyClosed _root_.Submodule _root_.Algebra _root_.AlgebraMonoidAlgebra _root_.Pointwise _root_.IsScalarTower _root_.Subring _root_.Set _root_.Filter _root_.algebraMap

variable {ι A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra A B]
  [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D] [IsScalarTower A B D]
  (I : Ideal A) [IsScalarTower A C D] (t : B) (s : C) [Away t D] [Away s D]

/-- Approximation by finitely generated subrings: if `z` lies in the `A`-span of a family
`f : ι → D`, then for all large finite `T ⊆ ι` and `S ⊆ A`, `z` lies in the span of `f(T)` over
the subring of `A` generated by `S`. -/
lemma eventually_mem_span_closure (f : ι → D) (z : D) (hz : z ∈ span A (range f)) :
    ∀ᶠ (T : Finset ι) (S : Finset A) in atTop, z ∈ span (Subring.closure (S : Set A)) (f '' T) := by
  classical
  -- Write `z = ∑ a i • f i`; let `T` contain the support of `a` and `S` the values of `a` there.
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  filter_upwards [mem_atTop a.support] with T hT
  filter_upwards [mem_atTop (a.support.image a)] with S hS
  refine sum_mem fun i hi ↦ ?_
  have h_coeff : a i ∈ closure (S : Set A) := subset_closure (hS (Finset.mem_image_of_mem a hi))
  exact smul_mem _ (⟨a i, h_coeff⟩ : closure (S : Set A)) (subset_span ⟨i, hT hi, rfl⟩)

/-- If `t` is the unit `τ` in `D = B[1 / t]`, then for every `x ∈ D` and all large enough integers
`j`, the element `τ ^ j * x` is the image of an element of `B`. -/
lemma eventually_zpow_mul_mem_range (τ : Dˣ) (hτ : (t : D) = τ) (x : D) :
    ∀ᶠ j : ℤ in atTop, IsInteger B (((τ ^ j : Dˣ) : D) * x) := by
  -- Some `x * t ^ n` is an `a ∈ B`; for `j = n + m` take `a * t ^ m`.
  obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : B), x * algebraMap B D t ^ n = algebraMap B D a :=
    Away.surj t x
  filter_upwards [mem_atTop (n : ℤ)] with j hj
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (n : ℤ) + m = j := Int.le.dest hj
  refine ⟨a * t ^ m, ?_⟩
  show algebraMap B D (a * t ^ m) = ((τ ^ ((n : ℤ) + m) : Dˣ) : D) * x
  simp [zpow_add, ← ha, hτ, mul_comm, mul_assoc]

/-- For a unit `τ` of `D`, every element of the algebra `A[τ, τ⁻¹]` is an `A`-combination of
integer powers of `τ`. -/
lemma mem_span_range_zpowers_of_mem_adjoin (τ : Dˣ) {x : D}
    (hx : x ∈ A[(τ : D), ((τ⁻¹ : Dˣ) : D)]) :
    x ∈ span A (range ((Units.coeHom D).comp (zpowersHom Dˣ τ))) := by
  let F : Multiplicative ℤ →* D := (Units.coeHom D).comp (zpowersHom Dˣ τ)
  -- `τ = F 1` and `τ⁻¹ = F (-1)`, so the monoid generated by `τ` and `τ⁻¹` lies in the range of `F`
  have h_pair : {(τ : D), ((τ⁻¹ : Dˣ) : D)} ⊆ (MonoidHom.mrange F : Set D) :=
    pair_subset ⟨.ofAdd 1, pow_one _⟩ ⟨.ofAdd (-1), pow_one _⟩
  rw [← Subalgebra.mem_toSubmodule, adjoin_eq_span] at hx
  exact span_mono ((MonoidHom.mrange F).closure_le.mpr h_pair) hx

/-- If `D` is integral over a subalgebra `L` and `G ⊆ D` is finite, then there is a finite `S ⊆ D`
such that `1`, the elements of `G` and the products of two elements of `S` lie in the `L`-span
of `S`. -/
lemma exists_finset_subset_span_of_isIntegral (L : Subalgebra A D)
    (hD : ∀ x : D, IsIntegral L x) (G : Set D) [Finite G] :
    ∃ S : Finset D, insert 1 G ∪ S * S ⊆ ↑(span L (S : Set D)) := by
  classical
  -- `S` generates the finite `L`-algebra `L[G]` as a module
  obtain ⟨S, hS⟩ : (adjoin L G).toSubmodule.FG := fg_adjoin_of_finite G.toFinite fun g _ ↦ hD g
  refine ⟨S, ?_⟩
  grw [hS, span_le.mp hS.le]
  simp [insert_subset]

/-- Let `M a b` be submodules of an `S`-algebra `R`, indexed by pairs of integers, with
`M a b * M c d ≤ M (a + c - k) (b + d + k)` for all `a, b, c, d`, and `1 ∈ M (-k) k`. Then every
power of `M (-k) k` lies in some `M i j`. -/
lemma exists_pow_le_of_mul_le {S R : Type} [CommRing S] [CommRing R] [Algebra S R]
    (M : ℤ → ℤ → Submodule S R) (k : ℤ) (h_one : (1 : R) ∈ M (-k) k)
    (h_mul : ∀ a b c d : ℤ, M a b * M c d ≤ M (a + c + -k) (b + d + k)) (n : ℕ) :
    ∃ i j : ℤ, M (-k) k ^ n ≤ M i j := by
  induction n with
  | zero => exact ⟨-k, k, one_le.mpr h_one⟩
  | succ n ih =>
    obtain ⟨i, j, h_le⟩ := ih
    exact ⟨i + -k + -k, j + k + k, by grw [pow_succ, h_le, h_mul]⟩

omit [Algebra B D] [Algebra C D] [IsScalarTower A B D] [IsScalarTower A C D] in
/-- Let `F` be a Noetherian `R`-submodule of `D`, for a subring `R` of `A`, let `φ : B × C → D` be
`A`-linear and `ϖ ∈ A`. Then for some `k`, every `z ∈ F` with `ϖ ^ (k + 1) z` in the image of `φ`
has `ϖ ^ k z` in the image of `φ`. -/
lemma exists_pow_smul_mem_range_of_pow_succ_smul_mem_range (R : Subring A)
    (F : Submodule R D) [IsNoetherian R F] (φ : B × C →ₗ[A] D) (ϖ : A) :
    ∃ k : ℕ, ∀ z : F, ϖ ^ (k + 1) • z.val ∈ φ.range.restrictScalars R →
      ϖ ^ k • z.val ∈ φ.range.restrictScalars R := by
  -- As `F` is Noetherian, the chain `{z ∈ F | ϖ ^ m • z ∈ range φ}` is not strictly increasing.
  let chain (m : ℕ) : Submodule R F := (φ.range.restrictScalars R).comap (ϖ ^ m • F.subtype)
  obtain ⟨k, h_not_lt⟩ : ∃ k : ℕ, ¬chain (k + 1) > chain k := WellFounded.not_rel_apply_succ chain
  -- the chain increases, since the image of `φ` is stable under multiplication by `ϖ`
  have h_mono : chain k ≤ chain (k + 1) := by
    rintro z ⟨v, hv⟩
    exact ⟨ϖ • v, by simp [hv, pow_succ', mul_smul]⟩
  exact ⟨k, not_lt_iff_le_imp_ge.mp h_not_lt h_mono⟩

lemma Icc_subset_Icc_union_Icc_union_Icc (i j k : ℤ) :
    Icc i j ⊆ Icc k j ∪ Icc i (-k) ∪ Icc (-k) k := by
  grind
/-- Let `D = B[1 / t] = C[1 / s]` with `t * s = 1` (`hts`) be integral over `A[t, s]` (`hD`), and
let `G ⊆ D` be finite. Then there are a subring `R` of `A` and an `R`-submodule `Y` of `D` such
that `Y` contains `1` and `G`, `Y` is Noetherian over `R`, and for each `n` there are
`R`-submodules `P`, `Q`, `M` of `D` with `P` in the image of `B`, `Q` in the image of `C`,
`M` finitely generated, `Y ^ n ≤ M ≤ P ⊔ Q ⊔ Y` (membership in `Icc`) and `P * Q ≤ M`. -/
lemma exists_isNoetherian_pow_le_fg (hts : (t * s : D) = 1)
    (hD : ∀ x : D, IsIntegral A[(t : D), (s : D)] x) (G : Set D) [Finite G] :
    ∃ (R : Subring A) (Y : Submodule R D),
      -- `Y` is a Noetherian `R`-module that contains `1` and `G`
      insert 1 G ⊆ Y ∧
      IsNoetherian R Y ∧
      -- each `Y ^ n` and a product `P * Q`, with `P` from `B` and `Q` from `C`, lie in a
      -- finitely generated `M ≤ P + Q + Y`
      ∀ n : ℕ, ∃ P : Submodule R D, P ≤ (IsScalarTower.toAlgHom R B D).toLinearMap.range ∧
        ∃ Q : Submodule R D, Q ≤ (IsScalarTower.toAlgHom R C D).toLinearMap.range ∧
        ∃ M : Submodule R D, M ∈ Icc (Y ^ n) (P ⊔ Q ⊔ Y) ∧
        M.FG ∧
        P * Q ≤ M := by
  classical
  -- `D` is integral over the Laurent polynomials `L = A[t, s]` in `τ = t`, so `L[G]` is finite over
  -- `L`, with generators `S`. Filter it by the modules `M a b` spanned by `τ ^ j * S`, `a ≤ j ≤ b`:
  -- large exponents come from `B`, very negative ones from `C`, and `Y = M (-k) k` is the middle.
  let τ : Dˣ := Units.mkOfMulEqOne (t : D) (s : D) hts
  let F : Multiplicative ℤ →* D := (Units.coeHom D).comp (zpowersHom Dˣ τ)
  let T : ℤ → D := F
  have hT (a b : Set ℤ) : T '' a * T '' b ⊆ T '' (a + b) := (image_mul F).ge
  let L : Subalgebra A D := A[(t : D), (s : D)]
  -- `S` spans the algebra `L[G]` over `L`, so `1`, `G` and `S * S` are `L`-combinations of `S`
  obtain ⟨S, h_gen⟩ := exists_finset_subset_span_of_isIntegral L hD G
  let X : Set D := insert 1 G ∪ S * S
  have h_comb (x : X) : ∃ r : S → L, ∑ g : S, r g • (g : D) = x :=
    mem_span_finset'.mp (h_gen x.prop)
  choose r hr using h_comb
  -- large powers of `τ` times `S` come from `B`, large powers of `τ⁻¹` times `S` from `C`
  have h_ends : ∀ᶠ k : ℤ in atTop, ∀ j ≥ k, ∀ x ∈ S,
      IsInteger B (((τ ^ j : Dˣ) : D) * x) ∧ IsInteger C (((τ⁻¹ ^ j : Dˣ) : D) * x) :=
    eventually_forall_ge_atTop.mpr (S.eventually_all.mpr fun x _ ↦
      (eventually_zpow_mul_mem_range t τ rfl x).and (eventually_zpow_mul_mem_range s τ⁻¹ rfl x))

  have h_laurent (x : L) : (x : D) ∈ span A (range T) :=
    mem_span_range_zpowers_of_mem_adjoin τ x.prop
  -- the finitely many `r x g ∈ L` involve only exponents in `[-k, k]`, with coefficients in the
  -- subring `R` generated by a large finite set `U`
  have h_coeff : ∀ᶠ (k : ℤ) in atTop, ∀ p : X × S, ∀ᶠ U : Finset A in atTop,
      (r p.fst p.snd : D) ∈ span (closure (U : Set A)) (T '' Finset.Icc (-k) k) :=
    Finset.tendsto_Icc_neg_atTop_atTop (eventually_all.mpr fun p : X × S ↦
      eventually_mem_span_closure T _ (h_laurent (r p.fst p.snd)))
  obtain ⟨k, h_end, h_mid⟩ := (h_ends.and h_coeff).exists
  obtain ⟨U, hU⟩ := (eventually_all.mpr h_mid).exists
  let R : Subring A := closure (U : Set A)
  let M (a b : ℤ) : Submodule R D := span R (T '' Icc a b * S : Set D)
  have hY : X ⊆ M (-k) k := by
    intro x hx
    have h_sum : ∑ g : S, (r ⟨x, hx⟩ g : D) * g ∈ span R (T '' Icc (-k) k) * span R (S : Set D) :=
      sum_mem fun g _ ↦ mul_mem_mul (by simpa using hU (⟨x, hx⟩, g)) (subset_span g.prop)
    have h_eq : ∑ g : S, (r ⟨x, hx⟩ g : D) * g = x := hr ⟨x, hx⟩
    rwa [h_eq, span_mul_span] at h_sum
  -- exponents add, and `S * S ⊆ M (-k) k` widens the range by `k` on each side
  have h_SS : (S * S : Set D) ⊆ M (-k) k := subset_union_right.trans hY
  have h_mul (a b c d : ℤ) : M a b * M c d ≤ M (a + c + -k) (b + d + k) :=
    calc M a b * M c d = span R (T '' Icc a b * T '' Icc c d * (S * S : Set D)) := by
          rw [span_mul_span, mul_mul_mul_comm]
      _ ≤ span R (T '' Icc a b * T '' Icc c d) * M (-k) k := by
          grw [← span_mul_span, h_SS, span_eq]
      _ ≤ M (a + c + -k) (b + d + k) := by
          grw [span_mul_span, ← mul_assoc, hT, hT, Icc_add_Icc_subset, Icc_add_Icc_subset]
  have h_noeth : IsNoetherianRing R := is_noetherian_subring_closure _ U.finite_toSet
  refine ⟨R, M (-k) k, subset_union_left.trans hY, isNoetherian_span_of_finite _ (toFinite _),
    fun n ↦ ?_⟩
  obtain ⟨i, j, h_le⟩ : ∃ i j : ℤ, M (-k) k ^ n ≤ M i j :=
    exists_pow_le_of_mul_le M k (hY (mem_union_left _ (mem_insert 1 G))) h_mul n
  have h_prod : M k j * M i (-k) ≤ M i j := by simpa using h_mul k j i (-k)
  refine ⟨M k j, span_le.mpr ?_, M i (-k), span_le.mpr ?_, M i j, ⟨h_le, ?_⟩,
    fg_span (toFinite _), h_prod⟩
  · -- the generators `τ ^ e * x` of `M k j` have `k ≤ e`
    refine mul_subset_iff.mpr (forall_mem_image.mpr fun e he x hx ↦ ?_)
    exact (h_end e he.left x hx).left
  · -- the generators `τ ^ e * x` of `M i (-k)` have `k ≤ -e`
    refine mul_subset_iff.mpr (forall_mem_image.mpr fun e he x hx ↦ ?_)
    have h_C : IsInteger C (((τ⁻¹ ^ (-e) : Dˣ) : D) * x) :=
      (h_end (-e) (le_neg.mp he.right) x hx).right
    rwa [inv_zpow', neg_neg] at h_C
  · -- `[i, j]` is covered by `[k, j]`, `[i, -k]` and `[-k, k]`
    simp only [M, ← span_union, ← union_mul, ← image_union]
    gcongr
    exact Icc_subset_Icc_union_Icc_union_Icc i j k

/-- Let `D = B[1 / t] = C[1 / s]` with `t * s = 1` be integral over `A[t, s]`, and let `A` map onto
the fibre product `B ×_D C` (`hA`). Let `x ∈ B` and `y ∈ C` have idempotent classes in `B / IB`
and `C / IC`, and let `x (1 - y) = ϖ α` and `y (1 - x) = ϖ β` in `D` for one `ϖ ∈ I`. Then one
`k ∈ A` has the class of `x` in `B / IB` and the class of `y` in `C / IC`. -/
lemma exists_common_lift_of_isIdempotentElem (hts : (t * s : D) = 1)
    (hD : ∀ x : D, IsIntegral A[(t : D), (s : D)] x)
    (hA : ∀ (x : B) (y : C), (x : D) = y → (x, y) ∈ range (algebraMap A (B × C))) {x : B} {y : C}
    (hx : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap A B)) x))
    (hy : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap A C)) y)) {ϖ : A} (hϖ : ϖ ∈ I)
    {α β : D} (hα : (x : D) * (1 - y) = ϖ • α) (hβ : (y : D) * (1 - x) = ϖ • β) :
    ∃ k : A,
      (k : B ⧸ I.map (algebraMap A B)) = Ideal.Quotient.mk (I.map (algebraMap A B)) x ∧
      (k : C ⧸ I.map (algebraMap A C)) = Ideal.Quotient.mk (I.map (algebraMap A C)) y := by
  -- Replace `x`, `y` by `p x`, `p y` with `p z = 1 - (1 - z ^ n) ^ n`: the classes mod `I` stay the
  -- same, and the images in `D` now agree modulo `ϖ ^ n`. For a suitable `n`, the difference is
  -- then removed by changing `p x` and `p y` by multiples of `ϖ`.
  obtain ⟨R, F, hGF, h_noeth, h_pow⟩ :=
    exists_isNoetherian_pow_le_fg t s hts hD {(x : D), (y : D), α, β}
  let φ : B × C →ₗ[A] D := (toAlgHom A B D).toLinearMap.coprod (-(toAlgHom A C D).toLinearMap)
  let N : Submodule R D := φ.range.restrictScalars R
  -- The algebra `E` generated by `F` lies in `B + C + F`, since every power of `F` does.
  have h_pow_le (n : ℕ) : F ^ n ≤ N ⊔ F := by
    obtain ⟨P, hP, Q, hQ, M, ⟨hFM, hM⟩, -⟩ := h_pow n
    simp only [N, φ, LinearMap.range_coprod, LinearMap.range_neg, restrictScalars_sup]
    grw [hFM, hM, hP, hQ]
    rfl
  obtain ⟨E, hFE, hE⟩ : ∃ E : Subalgebra R D, F ≤ E.toSubmodule ∧ E.toSubmodule ≤ N ⊔ F := by
    refine ⟨(DirectSum.coeAlgHom fun n : ℕ ↦ F ^ n).range, ?_⟩
    rw [← iSup_eq_toSubmodule_range]
    exact ⟨le_iSup_of_le 1 (pow_one F).ge, iSup_le h_pow_le⟩
  obtain ⟨hxE, hyE, hαE, hβE⟩ : (x : D) ∈ E ∧ (y : D) ∈ E ∧ α ∈ E ∧ β ∈ E := by
    simpa [subset_def] using hGF.trans hFE
  -- As `F` is Noetherian, the chain `{z ∈ F | ϖ ^ k • z ∈ B + C}` is not strictly increasing.
  obtain ⟨k, hk⟩ := exists_pow_smul_mem_range_of_pow_succ_smul_mem_range R F φ ϖ
  let n : ℕ := k + 1
  let p : B × C := 1 - (1 - (x, y) ^ n) ^ n
  -- `p u * (1 - p v)` is a multiple in `E` of `(u * (1 - v)) ^ n`.
  have h_dvd (u v : E) : u ^ n * (1 - v) ^ n ∣ (1 - (1 - u ^ n) ^ n) * (1 - v ^ n) ^ n :=
    mul_dvd_mul (by simpa using one_sub_dvd_one_sub_pow (1 - u ^ n) n)
      (pow_dvd_pow_of_dvd (one_sub_dvd_one_sub_pow v n) n)
  obtain ⟨i, hi⟩ := h_dvd ⟨(x : D), hxE⟩ ⟨(y : D), hyE⟩
  obtain ⟨j, hj⟩ := h_dvd ⟨(y : D), hyE⟩ ⟨(x : D), hxE⟩
  -- So `p x - p y = p x * (1 - p y) - p y * (1 - p x)` is `ϖ ^ n` times an element of `E`, which is
  -- `φ w + z` with `z ∈ F`.
  let δ : E := i * ⟨α, hαE⟩ ^ n - j * ⟨β, hβE⟩ ^ n
  obtain ⟨w, z, hwz⟩ : ∃ (w : B × C) (z : F), φ w + z = δ := by
    obtain ⟨⟨_, w, rfl⟩, z, hwz⟩ := mem_sup'.mp (hE δ.prop)
    exact ⟨w, z, hwz⟩
  have h_diff : φ (p - ϖ ^ n • w) = ϖ ^ n • z.val := by
    have h_pow_α : ((x : D) * (1 - y)) ^ n = (ϖ • α) ^ n := by rw [hα]
    have h_pow_β : ((y : D) * (1 - x)) ^ n = (ϖ • β) ^ n := by rw [hβ]
    simp [φ, p, δ, mul_pow, Subtype.ext_iff, smul_def', ← IsScalarTower.algebraMap_apply]
      at hi hj hwz h_pow_α h_pow_β ⊢
    linear_combination hi - hj + i.val * h_pow_α - j.val * h_pow_β - (ϖ : D) ^ n * hwz
  obtain ⟨v, hv⟩ : ∃ v : B × C, φ v = ϖ ^ k • z.val := hk z ⟨p - ϖ ^ n • w, h_diff⟩
  -- Thus `p x` and `p y`, changed by multiples of `ϖ`, have the same image in `D`.
  have h_ker : φ (p - ϖ ^ n • w - ϖ • v) = 0 := by
    rw [map_sub, h_diff, map_smul, hv, smul_smul, ← pow_succ', sub_self]
  obtain ⟨k', hk'⟩ : ∃ k' : A, algebraMap A (B × C) k' = p - ϖ ^ n • w - ϖ • v :=
    hA _ _ (eq_of_add_neg_eq_zero h_ker)
  -- Modulo `I`, `ϖ` vanishes and `x ^ n = x`, `y ^ n = y`, so `k'` has the classes of `x` and `y`.
  obtain ⟨h_fst, h_snd⟩ :
      algebraMap A B k' = 1 - (1 - x ^ n) ^ n - ϖ ^ n • w.fst - ϖ • v.fst ∧
      algebraMap A C k' = 1 - (1 - y ^ n) ^ n - ϖ ^ n • w.snd - ϖ • v.snd := by
    simpa [p, Prod.ext_iff] using hk'
  have h_ϖ {E : Type} [CommRing E] (ψ : A →+* E) : mk (I.map ψ) (ψ ϖ) = 0 :=
    eq_zero_iff_mem.mpr (I.mem_map_of_mem ψ hϖ)
  refine ⟨k', ?_, ?_⟩
  · rw [Algebra.cast, ← mk_algebraMap, h_fst]
    simp [hx, n, IsIdempotentElem.pow_succ_eq, smul_def', h_ϖ (algebraMap A B)]
  · rw [Algebra.cast, ← mk_algebraMap, h_snd]
    simp [hy, n, IsIdempotentElem.pow_succ_eq, smul_def', h_ϖ (algebraMap A C)]

/-- Let `ℓ` be a unit of `A` and `ζ ∈ A` a root of the `ℓ`-th cyclotomic polynomial. Then the image
of `ζ` under any ring map `ψ` from `A` to a domain is a primitive `ℓ`-th root of unity. -/
lemma isPrimitiveRoot_map_of_isRoot_cyclotomic {ℓ : ℕ} (hℓ : IsUnit (ℓ : A)) {ζ : A}
    (hζ : (cyclotomic ℓ A).IsRoot ζ) {S : Type} [CommRing S] [IsDomain S] (ψ : A →+* S) :
    IsPrimitiveRoot (ψ ζ) ℓ := by
  have h_neZero : NeZero (ℓ : S) := ⟨by simpa using (hℓ.map ψ).ne_zero⟩
  rw [← isRoot_cyclotomic_iff, ← map_cyclotomic ℓ ψ]
  exact hζ.map

/-- Logarithms of roots of unity on a spectrum. Let `ℓ` be a unit of `A` and `ζ ∈ A` a root of the
`ℓ`-th cyclotomic polynomial. If `y ^ ℓ = 1` in an `A`-algebra `S`, then there is a locally constant
`e : Spec S → ℕ` such that `y - ζ ^ e p` lies in each prime `p` of `S`. -/
lemma exists_locallyConstant_sub_pow_mem_of_pow_eq_one {ℓ : ℕ} [NeZero ℓ]
    (hℓ : IsUnit (ℓ : A)) {ζ : A} (hζ : (cyclotomic ℓ A).IsRoot ζ) {S : Type} [CommRing S]
    [Algebra A S] {y : S} (hy : y ^ ℓ = 1) :
    ∃ e : LocallyConstant (PrimeSpectrum S) ℕ, ∀ p : PrimeSpectrum S,
      y - algebraMap A S ζ ^ e p ∈ p.asIdeal := by
  -- In the domain `S / p`, the root of unity `y` is a power `ζ ^ i` with `i < ℓ`.
  have h_prim (p : PrimeSpectrum S) : IsPrimitiveRoot (algebraMap A (S ⧸ p.asIdeal) ζ) ℓ :=
    isPrimitiveRoot_map_of_isRoot_cyclotomic hℓ hζ _
  have h_exists (p : PrimeSpectrum S) :
      ∃ i < ℓ, algebraMap A (S ⧸ p.asIdeal) ζ ^ i = Ideal.Quotient.mk p.asIdeal y :=
    (h_prim p).eq_pow_of_pow_eq_one (by rw [← map_pow, hy, map_one])
  choose e h_lt he using h_exists
  refine ⟨⟨e, fun s ↦ ?_⟩, fun p ↦ Ideal.Quotient.eq.mp (he p).symm⟩
  -- The set of `p` with `e p ∈ s` is open: `y - ζ ^ i ∉ p` for all `i < ℓ` outside `s`.
  have h_eq : e ⁻¹' s = ⋂ i ∈ sᶜ ∩ Iio ℓ, (basicOpen (y - algebraMap A S ζ ^ i)).carrier := by
    ext p
    simp only [mem_preimage, mem_iInter, mem_inter_iff, mem_compl_iff, mem_Iio,
      TopologicalSpace.Opens.carrier_eq_coe, SetLike.mem_coe, mem_basicOpen,
      ← mk_eq_mk_iff_sub_mem, ← he, map_pow, Ideal.Quotient.mk_algebraMap]
    grind [(h_prim p).pow_inj (h_lt p)]
  rw [h_eq]
  exact (toFinite _).isOpen_biInter fun i _ ↦ isOpen_basicOpen

/-- Kummer theory. Let `A`, `D` be domains, `A`, `B`, `C` absolutely integrally closed, `ℓ` a prime
invertible in `A`, and `J`, `L`, `K` ideals of `B`, `C`, `D` with `J`, `L` mapping into `K`. If
every `ℓ`-th root of `1` in `D ⧸ K` lifts to some `W` with `W ^ ℓ = a * b`, `a ≡ 1` in `B ⧸ J` and
`b ≡ 1` in `C ⧸ L` (`h_factor`), then every locally constant `ZMod ℓ`-valued function on
`Spec (D ⧸ K)` is a difference of pull-backs from `Spec (B ⧸ J)` and `Spec (C ⧸ L)`. -/
lemma exists_locallyConstant_eq_sub_of_pow_eq_mul [IsDomain A] [IsDomain D] {ℓ : ℕ} [ThePrime ℓ]
    (hℓ : IsUnit (ℓ : A)) [IsAbsIntegrallyClosed A] [IsAbsIntegrallyClosed B]
    [IsAbsIntegrallyClosed C] {J : Ideal B} {L : Ideal C} {K : Ideal D}
    (hJK : J ≤ K.comap (algebraMap B D)) (hLK : L ≤ K.comap (algebraMap C D))
    (h_factor : ∀ w : D ⧸ K, w ^ ℓ = 1 → ∃ (a : B) (b : C) (W : D),
      W ^ ℓ = a * b ∧ mk J a = 1 ∧ mk L b = 1 ∧ w = mk K W)
    (v : (locConstSpec ⟨ZMod ℓ⟩).obj (.of (D ⧸ K))) :
    ∃ (a : (locConstSpec ⟨ZMod ℓ⟩).obj (.of (B ⧸ J)))
      (b : (locConstSpec ⟨ZMod ℓ⟩).obj (.of (C ⧸ L))),
      v = (locConstSpec ⟨ZMod ℓ⟩).map (ofHom (J.quotientMap K (algebraMap B D) hJK)) a -
        (locConstSpec ⟨ZMod ℓ⟩).map (ofHom (L.quotientMap K (algebraMap C D) hLK)) b := by
  -- Fix a primitive `ℓ`-th root of unity `ζ` in `A`. The function `ζ ^ v` is an `ℓ`-th root of `1`
  -- in `D ⧸ K`; lift it to `W = ζ ^ i * x * y` with `x`, `y` roots of `1` modulo `J`, `L`, and
  -- take logarithms to the base `ζ`.
  change LocallyConstant (PrimeSpectrum (D ⧸ K)) (ZMod ℓ) at v
  obtain ⟨ζ, hζ⟩ : ∃ x : A, (cyclotomic ℓ A).IsRoot x :=
    exists_root _ (cyclotomic.monic ℓ A) (by simp [NeZero.pos, natDegree_cyclotomic])
  -- `φ` turns a locally constant `u` with values in `A` into the element of `D ⧸ K` that equals
  -- `u p` in the localisation at each prime `p`.
  obtain ⟨φ, hφ⟩ : ∃ φ : LocallyConstant (PrimeSpectrum (D ⧸ K)) A →+* D ⧸ K,
      ∀ (u : LocallyConstant (PrimeSpectrum (D ⧸ K)) A) (q : PrimeSpectrum (D ⧸ K)),
        algebraMap (D ⧸ K) (Localization.AtPrime q.asIdeal) (φ u) =
          algebraMap A (Localization.AtPrime q.asIdeal) (u q) :=
    exists_ringHom_of_locallyConstant A (D ⧸ K)
  have hζ_pow : ζ ^ ℓ = 1 := (isPrimitiveRoot_map_of_isRoot_cyclotomic hℓ hζ (.id A)).pow_eq_one
  let z : LocallyConstant (PrimeSpectrum (D ⧸ K)) A := v.map fun x : ZMod ℓ ↦ ζ ^ x.val
  have h_root : z ^ ℓ = 1 :=
    LocallyConstant.ext fun p ↦ (pow_right_comm ζ (v p).val ℓ).trans (by simp [hζ_pow])
  obtain ⟨a, b, W, hW : W ^ ℓ = a * b, ha_one : mk J a = 1, hb_one : mk L b = 1,
      h_lift : φ z = mk K W⟩ :=
    h_factor (φ z) (by rw [← map_pow, h_root, map_one])
  obtain ⟨x, rfl⟩ : ∃ x : B, x ^ ℓ = a := exists_pow_eq ℓ a
  obtain ⟨y, rfl⟩ : ∃ y : C, y ^ ℓ = b := exists_pow_eq ℓ b
  -- `W` and `x * y` have the same `ℓ`-th power in the domain `D`.
  have hζ_D : IsPrimitiveRoot (algebraMap A D ζ) ℓ :=
    isPrimitiveRoot_map_of_isRoot_cyclotomic hℓ hζ (algebraMap A D)
  obtain ⟨i, -, rfl⟩ : ∃ i < ℓ, algebraMap A D ζ ^ i * (x * y) = W := by
    simpa [← mul_pow, ← mem_nthRoots, NeZero.pos, hζ_D.nthRoots_eq rfl] using hW
  obtain ⟨ex, hex : ∀ p : PrimeSpectrum (B ⧸ J), mk J x - (ζ : B ⧸ J) ^ ex p ∈ p.asIdeal⟩ :=
    exists_locallyConstant_sub_pow_mem_of_pow_eq_one hℓ hζ (y := mk J x) ha_one
  obtain ⟨ey, hey : ∀ p : PrimeSpectrum (C ⧸ L), mk L y - (ζ : C ⧸ L) ^ ey p ∈ p.asIdeal⟩ :=
    exists_locallyConstant_sub_pow_mem_of_pow_eq_one hℓ hζ (y := mk L y) hb_one
  refine ⟨ex.map fun m : ℕ ↦ (i : ZMod ℓ) + m, -ey.map fun m : ℕ ↦ (m : ZMod ℓ),
    LocallyConstant.ext fun p ↦ ?_⟩
  -- Let `η` be the image of `ζ` in the residue field of `p`. There `h_lift` reads
  -- `η ^ v = η ^ (i + ex + ey)`; as `η` has order `ℓ`, the exponents agree in `ZMod ℓ`.
  let ρ : D ⧸ K →+* p.asIdeal.ResidueField := algebraMap (D ⧸ K) p.asIdeal.ResidueField
  let η : p.asIdeal.ResidueField := ρ (algebraMap A (D ⧸ K) ζ)
  let pB : PrimeSpectrum (B ⧸ J) := p.comap (J.quotientMap K (algebraMap B D) hJK)
  let pC : PrimeSpectrum (C ⧸ L) := p.comap (L.quotientMap K (algebraMap C D) hLK)
  have hη : IsPrimitiveRoot η ℓ :=
    isPrimitiveRoot_map_of_isRoot_cyclotomic hℓ hζ (ρ.comp (algebraMap A (D ⧸ K)))
  -- `x` and `y` are powers of `η` at `p`, by `hex` and `hey` at the primes `pB` and `pC` below `p`
  have hx : ρ (algebraMap B (D ⧸ K) x) = η ^ ex pB := by
    simpa +zetaDelta [← p.asIdeal.algebraMap_residueField_eq_zero, sub_eq_zero,
      ← algebraMap_apply] using hex pB
  have hy : ρ (algebraMap C (D ⧸ K) y) = η ^ ey pC := by
    simpa +zetaDelta [← p.asIdeal.algebraMap_residueField_eq_zero, sub_eq_zero,
      ← algebraMap_apply] using hey pC
  -- `hφ` at `p`, read in the residue field, which is reached through the localisation at `p`
  have hv : ρ (φ z) = η ^ (v p).val := by
    simp only [ρ, η]
    rw [algebraMap_apply (D ⧸ K) (Localization.AtPrime p.asIdeal) _ (φ z), hφ, ← algebraMap_apply,
      ← algebraMap_apply, ← map_pow, LocallyConstant.map_apply, Function.comp_apply]
  have h_pow : η ^ (i + ex pB + ey pC) = η ^ (v p).val := by
    simpa [pow_add, hx, hy, h_lift, mul_assoc] using hv
  have h_sum : (i : ZMod ℓ) + ex pB + ey pC = v p := by
    simpa [(hη.isOfFinOrder NeZero.out).pow_eq_pow_iff_modEq, ← hη.eq_orderOf,
      ← ZMod.natCast_eq_natCast_iff] using h_pow
  exact h_sum.symm.trans (sub_neg_eq_add ((i : ZMod ℓ) + ex pB) (ey pC : ZMod ℓ)).symm

/-- The condition on the chart `R[1 / a]` of a line modulo the ideal `I` of `R`: `a * (a - 1) ∈ I`,
or the equation `ε + r * ε ^ 2 = 1` has a solution `ε ∈ R` for every `r ∈ I`. -/
def IsLineChartCase {R : Type} [CommRing R] (I : Ideal R) (a : R) : Prop :=
  a * (a - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : R, ε + r * ε ^ 2 = 1

omit [Away s D] in
/-- The case of a chart `B = A[1 / a]` in `exists_eq_locConstSpec_map_sub_map`. Let `1 - t = 1 / a`
in `B` and `s - 1 = 1 / (a - 1)` in `C`, let no element of the ideal `I` be a unit in `D`, and let
`a (a - 1) ∈ I` or `ε + r ε ^ 2 = 1` be solvable in `A` for every `r ∈ I`. If `w ^ ℓ - 1 = ϖ G` in
`D` with `ϖ ∈ I`, then `w ^ ℓ = (1 + ϖ e) (1 + ϖ f)` in `D` for some `e ∈ B` and `f ∈ C`. -/
lemma exists_pow_eq_mul_of_away {a : A} (ha : algebraMap A B a * (1 - t) = 1)
    (ha_sub : (algebraMap A C a - 1) * (s - 1) = 1) [Away a B] (h_case : IsLineChartCase I a)
    (h_no_unit : ¬∃ i ∈ I, IsUnit (algebraMap A D i)) {ℓ : ℕ} {w G : D} {ϖ : A} (hϖ : ϖ ∈ I)
    (hG : w ^ ℓ - 1 = algebraMap A D ϖ * G) :
    ∃ (e : B) (f : C), w ^ ℓ = (1 + ϖ • e : B) * (1 + ϖ • f : C) := by
  -- `D = A[1 / (a (a - 1))]`, because `a - 1` and `t` differ by the unit `1 - t` of `B = A[1 / a]`.
  have h_assoc : Associated (algebraMap A B (a - 1)) t :=
    ⟨.mkOfMulEqOne (1 - t) (algebraMap A B a) (by rw [mul_comm, ha]), by simp [sub_mul, ha]⟩
  have h_loc : Away (a * (a - 1)) D := .mul_of_associated a (a - 1) t h_assoc
  obtain ⟨m, j, hj⟩ : ∃ (m : ℕ) (j : A), G * algebraMap A D (a * (a - 1)) ^ m = algebraMap A D j :=
    h_loc.surj _ G
  obtain ⟨c, d, hcd⟩ : IsCoprime (a ^ m) ((a - 1) ^ m) := .pow (.sub_one_right_of_dvd dvd_rfl)
  -- `a (a - 1)` is a unit of `D`, so it is not in `I`.
  obtain ⟨ε, hε⟩ : ∃ ε : A, ε + c * d * j * ϖ * ε ^ 2 = 1 :=
    h_case.resolve_left (fun h ↦ h_no_unit ⟨_, h, h_loc.algebraMap_isUnit⟩) _ (I.mul_mem_left _ hϖ)
  refine ⟨ε • j • d • (1 - t) ^ m, ε • j • c • (s - 1) ^ m, ?_⟩
  -- In `D` let `U = (1 - t) ^ m` and `V = (s - 1) ^ m`, the inverses of `a ^ m` and `(a - 1) ^ m`.
  simp only [Algebra.smul_def, map_add, map_one, map_mul, map_pow, map_sub, ← algebraMap_apply]
  set U : D := (1 - (t : D)) ^ m
  set V : D := ((s : D) - 1) ^ m
  have h_U : (a : D) ^ m * U = 1 := by
    simpa [U, ← algebraMap_apply, ← mul_pow] using congrArg (fun x : B ↦ (x : D) ^ m) ha
  have h_V : ((a : D) - 1) ^ m * V = 1 := by
    simpa [V, ← algebraMap_apply, ← mul_pow] using congrArg (fun x : C ↦ (x : D) ^ m) ha_sub
  have h_cd : (c : D) * a ^ m + d * (a - 1) ^ m = 1 := by
    simpa using congrArg (algebraMap A D) hcd
  have h_j : G * (a ^ m * (a - 1) ^ m) = j := by rwa [map_mul, map_sub, map_one, mul_pow] at hj
  have h_ε : (ε : D) + c * d * j * ϖ * ε ^ 2 = 1 := by simpa using congrArg (algebraMap A D) hε
  have h_sum : d * U + c * V = U * V := by
    linear_combination U * V * h_cd - c * V * h_U - d * U * h_V
  have h_G : j * U * V = G := by
    linear_combination G * (a - 1) ^ m * V * h_U + G * h_V - U * V * h_j
  calc w ^ ℓ = 1 + ϖ * (j * U * V) * (ε + c * d * j * ϖ * ε ^ 2) := by
        rw [h_G, h_ε, mul_one, ← hG, add_sub_cancel]
    _ = (1 + ϖ * (ε * (j * (d * U)))) * (1 + ϖ * (ε * (j * (c * V)))) := by
        linear_combination -(ϖ * ε * j) * h_sum

/-- Two charts of a line modulo `I`: clopens of `Spec (B ⧸ J)` and `Spec (C ⧸ L)` with the same
preimage in `Spec (D ⧸ K)` are the basic opens of one element of `A`. Here `D = B[1 / t] = C[1 / s]`
with `t * s = 1` in `D` (`hts`), `D` is integral over `A[t, s]` (`hD`), `A` maps onto the
fibre product `B ×_D C` (`hA_onto`), and every element of an extension of `I` is a multiple of
the image of one element of `I` (`hI`). The ideals `J`, `L`, `K` are the extensions of `I` to
`B`, `C`, `D`. -/
lemma exists_eq_basicOpen_of_isClopen_of_preimage_eq (hts : (t * s : D) = 1)
    (hD : ∀ x : D, IsIntegral A[(t : D), (s : D)] x)
    (hA_onto : ∀ (x : B) (y : C), (x : D) = y → (x, y) ∈ range (algebraMap A (B × C)))
    (hI : ∀ {E : Type} [CommRing E] (ψ : A →+* E), ∀ x ∈ I.map ψ, ∃ i ∈ I, ψ i ∣ x)
    {J : Ideal B} {L : Ideal C} {K : Ideal D} (hJ : I.map (algebraMap A B) = J)
    (hL : I.map (algebraMap A C) = L) (hK : I.map (algebraMap A D) = K)
    (hJK : J ≤ K.comap (algebraMap B D)) (hLK : L ≤ K.comap (algebraMap C D))
    {x : Set (PrimeSpectrum (B ⧸ J))} {y : Set (PrimeSpectrum (C ⧸ L))}
    (hx : IsClopen x) (hy : IsClopen y)
    (h_preimage : PrimeSpectrum.comap (J.quotientMap K (algebraMap B D) hJK) ⁻¹' x =
      PrimeSpectrum.comap (L.quotientMap K (algebraMap C D) hLK) ⁻¹' y) :
    ∃ k : A, x = basicOpen (k : B ⧸ J) ∧ y = basicOpen (k : C ⧸ L) := by
  let r : B ⧸ J →+* D ⧸ K := J.quotientMap K (algebraMap B D) hJK
  let q : C ⧸ L →+* D ⧸ K := L.quotientMap K (algebraMap C D) hLK
  -- Clopens are basic opens of idempotents; lift the idempotents to `u ∈ B` and `v ∈ C`.
  obtain ⟨e, he : IsIdempotentElem e, rfl : x = basicOpen e⟩ := PrimeSpectrum.isClopen_iff.mp hx
  obtain ⟨f, hf : IsIdempotentElem f, rfl : y = basicOpen f⟩ := PrimeSpectrum.isClopen_iff.mp hy
  obtain ⟨u, rfl⟩ : ∃ u : B, mk J u = e := mk_surjective e
  obtain ⟨v, rfl⟩ : ∃ v : C, mk L v = f := mk_surjective f
  -- the images of `u` and `v` in `D / K` are idempotents with the same basic open, so they agree
  have huv : mk K (u : D) = mk K (v : D) :=
    basicOpen_injOn_isIdempotentElem (he.map r) (hf.map q) (SetLike.ext' h_preimage)
  have h_idem : IsIdempotentElem (mk K (v : D)) := hf.map q
  -- so `u (1 - v)` and `v (1 - u)` lie in `K = ID`
  have h_fst : (u : D) * (1 - v) ∈ K := by
    rw [← eq_zero_iff_mem, map_mul, map_sub, map_one, huv, h_idem.mul_one_sub_self]
  have h_snd : (v : D) * (1 - u) ∈ K := by
    rw [← eq_zero_iff_mem, map_mul, map_sub, map_one, huv, h_idem.mul_one_sub_self]
  subst hJ hL hK
  -- `hI` for the ring `D × D` gives one `ϖ ∈ I` that divides both elements
  have h_mem : ((u : D) * (1 - v), (v : D) * (1 - u)) ∈
      I.map ((algebraMap A D).prod (algebraMap A D)) := by
    apply (Ideal.ideal_prod_eq _).ge
    rw [Ideal.mem_prod, I.map_map, I.map_map, RingHom.fst_comp_prod, RingHom.snd_comp_prod]
    exact ⟨h_fst, h_snd⟩
  obtain ⟨ϖ, hϖ, ⟨α, β⟩, h_div⟩ := hI _ _ h_mem
  obtain ⟨hα, hβ⟩ : (u : D) * (1 - v) = ϖ • α ∧ (v : D) * (1 - u) = ϖ • β := by
    simpa [Algebra.smul_def] using h_div
  obtain ⟨k, hku, hkv⟩ : ∃ k : A,
      (k : B ⧸ I.map (algebraMap A B)) = mk (I.map (algebraMap A B)) u ∧
      (k : C ⧸ I.map (algebraMap A C)) = mk (I.map (algebraMap A C)) v :=
    exists_common_lift_of_isIdempotentElem I t s hts hD hA_onto he hf hϖ hα hβ
  exact ⟨k, by rw [hku], by rw [hkv]⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.SubringSplitting
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Subring end GRHReadable.Subring
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting absolutely integrally closed subrings with a Mayer–Vietoris sequence

This file gives a splitting step in an induction over the absolutely integrally closed subrings of
an algebraically closed field `K` that contain the image of `γ : D →+* K`. A subring `B` of this
kind that is not a valuation ring is replaced by the integral closures of `B[t]` and `B[1 / t]`,
as in the cover of a projective line by two charts. These two larger rings fit into a short exact
Mayer–Vietoris sequence of locally constant `ZMod ℓ`-valued functions on the spectra modulo `J`.

## Main definitions and results

* `New.Variety.absIntegrallyClosedSubrings`: the absolutely integrally closed subrings of `K`
  containing the image of `γ`.
* `New.Variety.absIntegrallyClosedSubrings.quotientFunctor`: the functor `B ↦ B / J B` on these
  subrings.
* `New.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`: the two larger
  rings and a short exact Mayer–Vietoris sequence of locally constant `ZMod ℓ`-valued functions on
  the spectra modulo `J`.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosed`: A is absolutely integrally closed: every monic polynomial
  over A of positive degree has a root in A.
* `New.ThePrime`: `ThePrime ℓ` fixes the prime `ℓ` (it extends `Fact ℓ.Prime`).
* `New.Variety.locConstSpec`: For an abelian group Λ, the functor on commutative rings sending A to
  the group of locally constant functions Spec A → Λ; it sends a ring map to pull-back along the map
  of spectra.
* `New.Variety.IsLineChartCase` (in `Lib.Cohomology.ProperBaseChange.LineCharts`): the condition on
  the chart `R[1 / a]` of a line modulo an ideal `I` of `R`.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

section SubringSplitting

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.GRHReadable.Subring _root_.Subring _root_.Ideal.Quotient _root_.IsLocalization _root_.IsLocalization.Away _root_.PrimeSpectrum _root_.Fact _root_.LocallyConstant _root_.IsLocalRing _root_.GRHReadable.Ideal _root_.Ideal _root_.LocalSubring

variable {ℓ : ℕ} {K : Type} [ThePrime ℓ] [Field K] {S T U : Subring K}
  [h : Fact (S ≤ T)] {D : CommRingCat} (J : Ideal D) (γ : D →+* K)

/-- The absolutely integrally closed subrings of `K` that contain the image of `γ`. -/
def absIntegrallyClosedSubrings : Set (Subring K) :=
  {B : Subring K | γ.range ≤ B ∧ IsAbsIntegrallyClosed B}

lemma absIntegrallyClosedSubrings.range_le {γ : D →+* K} (B : absIntegrallyClosedSubrings γ) :
  γ.range ≤ B.val := B.prop.1

lemma absIntegrallyClosedSubrings.isAbsIntegrallyClosed {γ : D →+* K}
    (B : absIntegrallyClosedSubrings γ) : IsAbsIntegrallyClosed B.val := B.prop.2

/-- For `B` in `absIntegrallyClosedSubrings γ`, the map `γ : D → K` with its values in `B`. -/
def absIntegrallyClosedSubrings.toRingHom {γ : D →+* K} (B : absIntegrallyClosedSubrings γ) :
    D →+* B.val :=
  γ.codRestrict B.val fun d ↦ B.prop.1 ⟨d, rfl⟩

/-- The ideal `J B` of `B` generated by the image of the ideal `J` of `D` under `γ`, which lands in
`B`. -/
abbrev absIntegrallyClosedSubrings.extendedIdeal (B : absIntegrallyClosedSubrings γ) :
    Ideal B.val :=
  J.map (γ.codRestrict B.val fun d ↦ B.prop.1 ⟨d, rfl⟩)

/-- The functor `B ↦ B / J B` on `absIntegrallyClosedSubrings γ`, ordered by inclusion. -/
def absIntegrallyClosedSubrings.quotientFunctor : absIntegrallyClosedSubrings γ ⥤ CommRingCat where
  obj B := of (B.val ⧸ extendedIdeal J γ B)
  map {B B'} l :=
    ofHom (quotientMap (extendedIdeal J γ B') (inclusion l.le) (map_le_of_le_comap le_comap_map))

/-- For `B ≤ B'` in `absIntegrallyClosedSubrings γ`, the ideal `J B` extends along the inclusion
`B → B'` to `J B'`. -/
lemma absIntegrallyClosedSubrings.map_extendedIdeal {B B' : absIntegrallyClosedSubrings γ}
    (h_le : B ≤ B') : (extendedIdeal J γ B).map (inclusion h_le) = extendedIdeal J γ B' :=
  J.map_map _ (inclusion h_le)

/-- Let divisibility in `D` be total (`PreValuationRing D`), and let `ψ : B → E` be a ring map. If
`x` lies in the extension of `J B` along `ψ`, then `ψ i` divides `x` for one `i ∈ J B`. -/
lemma absIntegrallyClosedSubrings.exists_mem_extendedIdeal_dvd [PreValuationRing D]
    (B : absIntegrallyClosedSubrings γ) {E : Type} [CommRing E] (ψ : B.val →+* E) (x : E)
    (hx : x ∈ (extendedIdeal J γ B).map ψ) : ∃ i ∈ extendedIdeal J γ B, ψ i ∣ x := by
  -- The extension of `J B` along `ψ` is the extension of `J` along `ψ ∘ ι`, for `ι : D → B`.
  let ι : D →+* B.val := toRingHom B
  obtain ⟨d, hd, hdx⟩ : ∃ d ∈ J, (ψ.comp ι) d ∣ x :=
    exists_map_dvd_of_mem_map ((J.map_map ι ψ).le hx)
  exact ⟨ι d, mem_map_of_mem ι hd, hdx⟩

/-- If `ℓ` is invertible in `D`, then it is invertible in every member of
`absIntegrallyClosedSubrings γ`. -/
lemma absIntegrallyClosedSubrings.isUnit_natCast_of_isUnit {γ : D →+* K} {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : D)) (B : absIntegrallyClosedSubrings γ) : IsUnit (ℓ : B.val) := by
  simpa using hℓ.map (toRingHom B)

/-- For subrings `S ≤ T` of `K` (the instance `Fact (S ≤ T)`), `T` is an `S`-algebra through the
inclusion. -/
instance instAlgebraSubtypeMemSubring_solutions : Algebra S T := (inclusion h.out).toAlgebra

/-- The inclusions of subrings `S ≤ T ≤ U` of `K` form a scalar tower. -/
instance instIsScalarTowerSubtypeMemSubring_solutions [Fact (T ≤ U)] [Fact (S ≤ U)] : IsScalarTower S T U := .of_algebraMap_eq' rfl

/-- Let `S ≤ T` be subrings of `K` with `S` absolutely integrally closed, and let `y ∈ T` be the
inverse of `x ∈ S`. If `T` lies in every absolutely integrally closed subring that contains `S` and
`y`, then `T` is the localisation of `S` away from `x`. Here `T` is an `S`-algebra through the
inclusion. -/
lemma IsAbsIntegrallyClosed.isLocalization_away {S T : Subring K} [h : Fact (S ≤ T)]
    (hS : IsAbsIntegrallyClosed S) (x : S) {y : K} (hy : y ∈ T) (h_inv : (x : K) * y = 1)
    (h_min : ∀ {U : Subring K}, IsAbsIntegrallyClosed U → S ≤ U → y ∈ U → T ≤ U) :
    IsLocalization.Away x T := by
  have hx_unit : IsUnit (S.subtype x) := .of_mul_eq_one y h_inv
  let φ : Localization.Away x →+* K := Localization.awayLift S.subtype x hx_unit
  have φ_algebraMap (r : S) : φ (algebraMap S (Localization.Away x) r) = r := lift_eq x hx_unit r
  have φ_invSelf : φ (invSelf x) = y := by
    rw [eq_inv_of_mul_eq_one_right h_inv, ← φ_algebraMap]
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_invSelf, map_one])
  -- The image of `S[1/x]` in `K` is absolutely integrally closed and contains `S` and `y`.
  have h_closed : IsAbsIntegrallyClosed φ.range :=
    (hS.of_isLocalization (.powers x)).of_surjective φ.rangeRestrict_surjective
  have h_le : T ≤ φ.range :=
    h_min h_closed (fun r hr ↦ ⟨_, φ_algebraMap ⟨r, hr⟩⟩) ⟨invSelf x, φ_invSelf⟩
  -- So every `z ∈ T` is `r / x ^ n` with `r ∈ S`; and `x` is a unit of `T`, with inverse `y`.
  refine .mk x (.of_mul_eq_one ⟨y, hy⟩ (Subtype.ext h_inv)) (fun z ↦ ?_) fun a b hab ↦ ?_
  · obtain ⟨u, hu⟩ : ∃ u : Localization.Away x, φ u = z := h_le z.prop
    obtain ⟨n, r, hr⟩ := surj x u
    have h_clear : (z : K) * (x : K) ^ n = r := by
      rw [← hu, ← φ_algebraMap x, ← map_pow, ← map_mul, hr, φ_algebraMap]
    exact ⟨n, r, Subtype.ext h_clear⟩
  · exact ⟨0, by rw [inclusion_injective h.out hab]⟩

/-- An element `a` of a subring `S` of a field `F` with `a ≠ 0` and `a⁻¹ ∈ S` is a unit of `S`. -/
lemma _root_.GRHReadable.Subring.isUnit_of_inv_mem {F : Type*} [Field F] {S : Subring F} (a : S)
    (ha : (a : F) ≠ 0) (h_mem : (a : F)⁻¹ ∈ S) : IsUnit a :=
  .of_mul_eq_one ⟨(a : F)⁻¹, h_mem⟩ (Subtype.ext (mul_inv_cancel₀ ha))

/-- Let `b` be an element of a subring `S` of a field `F` such that neither `b` nor `1 - b` is a
unit of `S`. Then `t = 1 - b⁻¹` satisfies `t ∉ S`, `t⁻¹ ∉ S` and `b * (1 - t) = 1`. -/
lemma _root_.GRHReadable.Subring.exists_notMem_and_inv_notMem_of_not_isUnit {F : Type*} [Field F]
    {S : Subring F} (b : S) (hb : ¬IsUnit b) (h_one_sub : ¬IsUnit (1 - b)) :
    ∃ t : F, t ∉ S ∧ t⁻¹ ∉ S ∧ b * (1 - t) = 1 := by
  -- With `t = 1 - b⁻¹`, `1 - t = b⁻¹` and `t⁻¹ = 1 - (1 - b)⁻¹`.
  have hb_ne_zero : (b : F) ≠ 0 := fun h ↦ h_one_sub (by simp [ZeroMemClass.coe_eq_zero.mp h])
  have h_sub_ne_zero : 1 - (b : F) ≠ 0 := fun h ↦
    hb (by simp [show b = 1 from Subtype.ext (sub_eq_zero.mp h).symm])
  refine ⟨1 - (b : F)⁻¹, fun h_mem ↦ hb ?_, fun h_mem ↦ h_one_sub ?_, by simp [hb_ne_zero]⟩
  · exact Subring.isUnit_of_inv_mem b hb_ne_zero (by simpa using S.sub_mem S.one_mem h_mem)
  · have h_inv : (1 - (b : F))⁻¹ = 1 - (1 - (b : F)⁻¹)⁻¹ := by grind
    have h_inv_mem : (1 - (b : F))⁻¹ ∈ S := by
      simpa only [h_inv] using S.sub_mem S.one_mem h_mem
    exact Subring.isUnit_of_inv_mem (1 - b) h_sub_ne_zero h_inv_mem

/-- The integral closure in `K` of the subring `S[s]` generated by `S` and `s`. -/
def integralClosureAdjoin (S : Subring K) (s : K) : Subring K :=
  (integralClosure ↥(S ⊔ closure {s}) K).toSubring

/-- For a subring `U` of `K` that is integrally closed in `K`, the integral closure of `S[s]` lies
in `U` if and only if `S ≤ U` and `s ∈ U`. -/
lemma integralClosureAdjoin_le_iff {s : K} [IsIntegrallyClosedIn U K] :
    integralClosureAdjoin S s ≤ U ↔ S ≤ U ∧ s ∈ U := by
  refine integralClosure_subring_le_iff.trans (sup_le_iff.trans ?_)
  rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe]

/-- Let `S ≤ T` be subrings of `K`, so that `T` is an `S`-algebra, and let `s, t ∈ T`. If `T` lies
in the subring generated by the integral closures of `S[s]` and `S[t]`, then every `x ∈ T` is
integral over the `S`-subalgebra `S[s, t]` of `T`. -/
lemma isIntegral_adjoin_pair_of_le_sup {S T : Subring K} [h : Fact (S ≤ T)] (s t : T)
    (hT : T ≤ integralClosureAdjoin S s ⊔ integralClosureAdjoin S t) (x : T) :
    IsIntegral (Algebra.adjoin S {s, t}) x := by
  let L : Subalgebra S T := Algebra.adjoin S {s, t}
  let N : Subalgebra L K := integralClosure L K
  -- For `u ∈ L`, the integral closure of `S[u]` lies in the integral closure `N` of `L` in `K`.
  have hS_le_N : S ≤ N.toSubring := fun b hb ↦ N.algebraMap_mem (algebraMap S L ⟨b, hb⟩)
  have h_le_N (u : T) (hu : u ∈ L) : integralClosureAdjoin S u ≤ N.toSubring :=
    integralClosureAdjoin_le_iff.mpr ⟨hS_le_N, N.algebraMap_mem ⟨u, hu⟩⟩
  have h_sup_le : integralClosureAdjoin S s ⊔ integralClosureAdjoin S t ≤ N.toSubring :=
    sup_le (h_le_N s (Algebra.subset_adjoin (by simp))) (h_le_N t (Algebra.subset_adjoin (by simp)))
  have hx : IsIntegral L (algebraMap T K x) := h_sup_le (hT x.prop)
  exact hx.tower_bot (subtype_injective T)

/-- Let `S ≤ S₁, S₂ ≤ T` be subrings of `K`, each an algebra over the smaller ones through the
inclusion, with `S₁ ⊓ S₂ = S`. If `x ∈ S₁` and `y ∈ S₂` have the same image in `T`, then `(x, y)` is
the image of one element of `S`. -/
lemma mem_range_algebraMap_prod_of_inf_eq {S S₁ S₂ T : Subring K} [Fact (S ≤ S₁)] [Fact (S ≤ S₂)]
    [Fact (S₁ ≤ T)] [Fact (S₂ ≤ T)] (h_inf : S₁ ⊓ S₂ = S) (x : S₁) (y : S₂)
    (hxy : algebraMap S₁ T x = algebraMap S₂ T y) :
    (x, y) ∈ Set.range (algebraMap S (S₁ × S₂)) := by
  have h_val : (x : K) = y := congrArg Subtype.val hxy
  have hx : (x : K) ∈ S := h_inf.le ⟨x.prop, by simp [h_val]⟩
  exact ⟨⟨x, hx⟩, Prod.ext rfl (Subtype.ext h_val)⟩

/-- Let the images of `f₁ : X₁ → X` and `f₂ : X₂ → X` cover `X`. Locally constant functions `x` on
`X₁` and `y` on `X₂` are pull-backs of one locally constant function on `X` if, for each value
`c`, their fibres over `c` are the preimages of one open subset of `X`. -/
lemma exists_locallyConstant_of_fibers {X X₁ X₂ Z : Type*} [TopologicalSpace X]
    [TopologicalSpace X₁] [TopologicalSpace X₂] {f₁ : X₁ → X} {f₂ : X₂ → X}
    (h_cover : ∀ p : X, p ∈ Set.range f₁ ∨ p ∈ Set.range f₂)
    (x : LocallyConstant X₁ Z) (y : LocallyConstant X₂ Z)
    (h_fiber : ∀ c : Z, ∃ W : Set X, IsOpen W ∧ x ⁻¹' {c} = f₁ ⁻¹' W ∧ y ⁻¹' {c} = f₂ ⁻¹' W) :
    ∃ f : LocallyConstant X Z, (∀ p : X₁, f (f₁ p) = x p) ∧ ∀ p : X₂, f (f₂ p) = y p := by
  choose W hW_open hWx hWy using h_fiber
  -- Each point of `X` lies in exactly one of the sets `W c`.
  have exists_value (p : X) : ∃ c : Z, ∀ k : Z, c = k ↔ p ∈ W k := by
    obtain ⟨p₁, rfl⟩ | ⟨p₂, rfl⟩ := h_cover p
    exacts [⟨x p₁, fun k ↦ Set.ext_iff.mp (hWx k) p₁⟩, ⟨y p₂, fun k ↦ Set.ext_iff.mp (hWy k) p₂⟩]
  choose f hf using exists_value
  have h_fiber_eq (c : Z) : f ⁻¹' {c} = W c := Set.ext fun p ↦ hf p c
  have h_lc : IsLocallyConstant f :=
    IsLocallyConstant.iff_isOpen_fiber.mpr fun c ↦ by simpa only [h_fiber_eq] using hW_open c
  exact ⟨⟨f, h_lc⟩, fun p ↦ (hf (f₁ p) (x p)).mpr ((hWx (x p)).subset rfl),
    fun p ↦ (hf (f₂ p) (y p)).mpr ((hWy (y p)).subset rfl)⟩

/-- Let `F` be a functor from a preorder to abelian groups, and `a ≤ b₁ ≤ c`, `a ≤ b₂ ≤ c`. The
property that the sequence `0 → F a → F b₁ × F b₂ → F c → 0` is exact, where the first map is the
pair of the maps induced by `F` and the second is their difference. -/
structure IsMayerVietorisExact {P : Type*} [Preorder P] (F : P ⥤ Ab) {a b₁ b₂ c : P}
    (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) : Prop where
  /-- Exactness on the left: an element that vanishes in `F b₁` and in `F b₂` is zero. -/
  eq_zero (f : F.obj a) (hf₁ : F.map l₁.hom f = 0) (hf₂ : F.map l₂.hom f = 0) : f = 0
  /-- Exactness in the middle: two elements with the same image in `F c` come from `F a`. -/
  exists_glue (x : F.obj b₁) (y : F.obj b₂) (hxy : F.map h₁.hom x = F.map h₂.hom y) :
    ∃ f : F.obj a, F.map l₁.hom f = x ∧ F.map l₂.hom f = y
  /-- Exactness on the right: every element of `F c` is a difference. -/
  exists_eq_sub (z : F.obj c) :
    ∃ (x : F.obj b₁) (y : F.obj b₂), z = F.map h₁.hom x - F.map h₂.hom y

/-- For every prime `p` of `B / J B` there is a valuation ring `V` of `K` containing `B` such that,
for every `B' ∈ absIntegrallyClosedSubrings γ` with `B ≤ B' ≤ V`, `p` is the contraction of a prime
of `B' / J B'`. -/
lemma absIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap
    (B : absIntegrallyClosedSubrings γ) (p : PrimeSpectrum ((quotientFunctor J γ).obj B)) :
    ∃ V : ValuationSubring K, B.val ≤ V.toSubring ∧
      ∀ (B' : absIntegrallyClosedSubrings γ) (l : B ≤ B'), B'.val ≤ V.toSubring →
        p ∈ Set.range (PrimeSpectrum.comap ((quotientFunctor J γ).map l.hom).hom) := by
  let q : PrimeSpectrum B.val := p.comap (mk (extendedIdeal J γ B))
  obtain ⟨V, hV_le⟩ : ∃ V : ValuationSubring K, ofPrime B.val q.asIdeal ≤ V.toLocalSubring :=
    (ofPrime B.val q.asIdeal).exists_le_valuationSubring
  -- `V` dominates the localisation of `B` at `q`, so `q` is the centre of `V` on `B`.
  obtain ⟨hV, hV_local⟩ : ∃ h_le : (ofPrime B.val q.asIdeal).toSubring ≤ V.toSubring,
      IsLocalHom (Subring.inclusion h_le) := LocalSubring.le_def.mp hV_le
  have hBV : B.val ≤ V.toSubring := (le_ofPrime B.val q.asIdeal).trans hV
  have h_centre (a : B.val) : (⟨a, hBV a.prop⟩ : V) ∈ maximalIdeal V ↔ a ∈ q.asIdeal :=
    (map_mem_nonunits_iff (inclusion hV) _).trans (AtPrime.to_map_mem_maximal_iff _ q.asIdeal a)
  refine ⟨V, hBV, fun B' l hB'V ↦ ?_⟩
  -- Take the contraction of the maximal ideal of `V`, which contains `J`.
  have hJ : extendedIdeal J γ B' ≤ (maximalIdeal V).comap (inclusion hB'V) := by
    refine map_le_of_le_comap fun d hd ↦ ?_
    have h_mem_q : absIntegrallyClosedSubrings.toRingHom B d ∈ q.asIdeal :=
      ker_le_comap _ (mk_ker.ge (mem_map_of_mem _ hd))
    exact (h_centre _).mpr h_mem_q
  refine ⟨.comap (quotientMap (maximalIdeal V) (inclusion hB'V) hJ) ⊥, ?_⟩
  -- A class `a` is in either prime iff `a` lies in the centre of `V` on `B`.
  ext ⟨a⟩
  exact eq_zero_iff_mem.trans (h_centre a)

section Splitting

variable {γ} {B B₁ B₂ B₃ : absIntegrallyClosedSubrings γ}

/-- `B` splits into the strictly larger rings `B₁` and `B₂`, which generate `B₃`: every valuation
ring of `K` over `B` contains one of the two. -/
structure absIntegrallyClosedSubrings.IsSplitting (B B₁ B₂ B₃ : absIntegrallyClosedSubrings γ) :
    Prop where
  /-- `B₁` is strictly larger than `B`. -/
  lt_left : B < B₁
  /-- `B₂` is strictly larger than `B`. -/
  lt_right : B < B₂
  /-- `B₃` is the subring of `K` generated by `B₁` and `B₂`. -/
  eq_sup : B₃.val = B₁.val ⊔ B₂.val
  /-- A valuation ring of `K` that contains `B` contains `B₁` or `B₂`. -/
  le_or_le (V : ValuationSubring K) (hV : B.val ≤ V.toSubring) :
    B₁.val ≤ V.toSubring ∨ B₂.val ≤ V.toSubring

lemma absIntegrallyClosedSubrings.IsSplitting.left_le (h_split : IsSplitting B B₁ B₂ B₃) :
    B₁ ≤ B₃ :=
  Subtype.coe_le_coe.mp (le_sup_left.trans h_split.eq_sup.ge)

lemma absIntegrallyClosedSubrings.IsSplitting.right_le (h_split : IsSplitting B B₁ B₂ B₃) :
    B₂ ≤ B₃ :=
  Subtype.coe_le_coe.mp (le_sup_right.trans h_split.eq_sup.ge)

/-- The spectra of `B₁ / J B₁` and `B₂ / J B₂` cover that of `B / J B`. -/
lemma absIntegrallyClosedSubrings.IsSplitting.mem_range_comap_or (h_split : IsSplitting B B₁ B₂ B₃)
    (p : PrimeSpectrum ((quotientFunctor J γ).obj B)) :
    p ∈ Set.range (PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.lt_left.le.hom).hom) ∨
      p ∈ Set.range
        (PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.lt_right.le.hom).hom) := by
  obtain ⟨V, hBV, h_range⟩ := exists_valuationSubring_mem_range_comap J γ B p
  exact (h_split.le_or_le V hBV).imp (h_range B₁ _) (h_range B₂ _)

/-- Let `B` split into `B₁` and `B₂`, generating `B₃` (`IsSplitting`). A locally constant
`ZMod ℓ`-valued function on `Spec (B / J B)` that vanishes after pull-back to `Spec (B₁ / J B₁)` and
to `Spec (B₂ / J B₂)` is zero, because these two spectra cover `Spec (B / J B)`. -/
lemma absIntegrallyClosedSubrings.IsSplitting.eq_zero_of_map_eq_zero
    (h_split : IsSplitting B B₁ B₂ B₃) (f : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).obj B)
    (hf₁ : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.lt_left.le.hom f = 0)
    (hf₂ : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.lt_right.le.hom f = 0) :
    f = 0 := by
  refine LocallyConstant.ext fun p ↦ ?_
  obtain ⟨p₁, rfl⟩ | ⟨p₂, rfl⟩ := h_split.mem_range_comap_or J p
  exacts [LocallyConstant.congr_fun hf₁ p₁, LocallyConstant.congr_fun hf₂ p₂]

/-- Let `B` split into `B₁` and `B₂`, generating `B₃` (`IsSplitting`). If compatible clopens of
`Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` come from one open of `Spec (B / J B)` (`h_clopen`), then
locally constant `ZMod ℓ`-valued `x` on `Spec (B₁ / J B₁)` and `y` on `Spec (B₂ / J B₂)` with
the same pull-back to `Spec (B₃ / J B₃)` are the pull-backs of one such function on
`Spec (B / J B)`. -/
lemma absIntegrallyClosedSubrings.IsSplitting.exists_map_eq_and_map_eq
    (h_split : IsSplitting B B₁ B₂ B₃)
    (h_clopen : ∀ (X₁ : Set (PrimeSpectrum ((quotientFunctor J γ).obj B₁)))
      (X₂ : Set (PrimeSpectrum ((quotientFunctor J γ).obj B₂))), IsClopen X₁ → IsClopen X₂ →
      PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.left_le.hom).hom ⁻¹' X₁ =
        PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.right_le.hom).hom ⁻¹' X₂ →
      ∃ W : Set (PrimeSpectrum ((quotientFunctor J γ).obj B)), IsOpen W ∧
        X₁ = PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.lt_left.le.hom).hom ⁻¹' W ∧
        X₂ = PrimeSpectrum.comap ((quotientFunctor J γ).map h_split.lt_right.le.hom).hom ⁻¹' W)
    (x : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).obj B₁)
    (y : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).obj B₂)
    (hxy : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.left_le.hom x =
      (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.right_le.hom y) :
    ∃ f : (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).obj B,
      (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.lt_left.le.hom f = x ∧
      (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩).map h_split.lt_right.le.hom f = y := by
  -- The fibres of `x` and `y` over `c` are clopens with the same preimage in `Spec (B₃ / J B₃)`.
  obtain ⟨f, hf₁, hf₂⟩ := exists_locallyConstant_of_fibers (h_split.mem_range_comap_or J) x y
    fun c ↦ h_clopen _ _ (x.isLocallyConstant.isClopen_fiber c)
      (y.isLocallyConstant.isClopen_fiber c)
      (Set.ext fun p ↦ (LocallyConstant.congr_fun hxy p).congr_left)
  exact ⟨f, LocallyConstant.ext hf₁, LocallyConstant.ext hf₂⟩

end Splitting

end New.Variety

end SubringSplitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.TorsionTheories
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

/-! ### Total cohomology over a slice -/

/-! ### Tests over a ring, coefficients, families of ideals, theories -/

variable {A : Type}
  [CommRing A]
  {ℓ : ℕ}
  (ι : C ⥤ CommRingCat.{0})

variable {ι : C ⥤ CommRingCat.{0}}

/-! ### The theory of locally constant functions -/

variable [NeZero ℓ] [HasFlatValues N]

/-- For `ℓ ≠ 0` and a functor `N` from `C` to abelian groups with flat values, the sequence
`0 → N → N → N / ℓN → 0` is short exact; its maps are multiplication by `ℓ` and the quotient map
`abCoker.π`. -/
lemma shortExact_nsmul_abCoker :
    ∃ w : (ℓ • 𝟙 N) ≫ abCoker.π (ℓ • 𝟙 N) = 0,
      ShortComplex.ShortExact ⟨ℓ • 𝟙 N, abCoker.π (ℓ • 𝟙 N), w⟩ := by
  refine shortExact_of_app (fun c ↦ ?_) (fun _ ↦ eq_zero_iff) fun _ ↦ mk_surjective
  -- a flat `ℤ`-module is torsion-free, so multiplication by `ℓ ≠ 0` is injective
  have h_flat : Module.Flat ℤ (N.obj c) := HasFlatValues.flat c
  exact (HasUniqueDiv.of_isTorsionFree ℤ _).nsmul_right_injective NeZero.out

end Theories

end New.Variety

end
end GRHReadable
end


