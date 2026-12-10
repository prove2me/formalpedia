-- Prove2me | Definitions.hex_04.hex_0d.Def_GRHReadableT041
-- name    : GRHReadableT041
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:15:34.329082+00:00
-- url     : https://prove2.me/theorems/040d747d-1ea2-55d2-ae32-1a32b63465ee
-- title:
--   Definitions bundle GRHReadableT041 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 58 declarations of that development: 9 definitions, 1 inductive type or structure, 2 instances and 46 theorems. The definitions and types are `GRHReadable.New.GermClass`, `GRHReadable.New.Variety.CutsOutLocus`, `GRHReadable.New.Variety.commaUnitLocus`, `GRHReadable.New.Variety.flatAlgebras`, `GRHReadable.New.Variety.flatAway`, `GRHReadable.New.Variety.flatToAway`, `GRHReadable.New.Variety.flatUnitLocus`, `GRHReadable.New.Variety.formCoord`, `GRHReadable.New.Variety.formTensor`, `GRHReadable.New.Variety.someUnitLocus`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Etale.EllAdicCohomology`, `Lib.Cohomology.Etale.RelativeChains`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.Cohomology.Hodge.DepthVanishing`, `Lib.Cohomology.Hodge.GrothendieckSymbol`, `Lib.Cohomology.Hodge.Kunneth`, `Lib.Cohomology.PointClass.NoetherNormalization`, `Lib.General.Algebra.PerfectAlgebras`, `Lib.General.Geometry.SerreTheorem`, `Lib.Shimura.ArcExtension`, `Lib.Shimura.ComplexTheta.DimensionFormula`, `Lib.Shimura.GoodReduction.TorsionSizes`, `Lib.Shimura.ThetaNormality.NormalGeneration`, `Lib.Shimura.Uniformisation.AdelicFrames`, `Lib.Shimura.Uniformisation.HolomorphicFamilies`.
--
--   **Imports.** It imports the bundles `GRHReadableT023`, `GRHReadableT024`, `GRHReadableT026`, `GRHReadableT028`, `GRHReadableT029` and `GRHReadableT030` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT057`, `GRHReadableT058`, `GRHReadableT059` and `GRHReadableT071`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_3e.Def_GRHReadableT023
import Definitions.hex_72.hex_66.Def_GRHReadableT024
import Definitions.hex_64.hex_0e.Def_GRHReadableT026
import Definitions.hex_fb.hex_02.Def_GRHReadableT028
import Definitions.hex_a1.hex_58.Def_GRHReadableT029
import Definitions.hex_19.hex_11.Def_GRHReadableT030

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-! ### Bijective comparisons and representable functors -/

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

/-- For an adjunction `φ ⊣ U`, restriction along `U` followed by the counit identifies the
cohomology of `Y'` with coefficients `φ ⋙ F` and that of `U ⋙ Y'` with coefficients `F`. -/
lemma isBijective_of_adj {U : C ⥤ C'} (a : φ ⊣ U) :
    IsBijective (F := φ ⋙ F) ⟨U, whiskerRight a.counit F⟩ (freeAbMap (𝟙 (U ⋙ Y'))) := by
  -- Over `y` in `Y' A` the universal point is the image of `y` under the unit `A ⟶ U (φ A)`.
  refine HasUniversalPoints.isBijective fun A y ↦
    ⟨φ.obj A, Y'.map (a.unit.app A) y, a.unit.app A, rfl, fun D z f hz ↦ ?_, ?_⟩
  · -- by adjunction `f : A ⟶ U D` factors through the unit by a unique `g : φ A ⟶ D`
    obtain ⟨g, rfl, h_uniq⟩ : ∃! g : φ.obj A ⟶ D, a.unit.app A ≫ U.map g = f :=
      (a.homEquiv A D).bijective.existsUnique f
    -- and this `g` carries the universal point to `z = f y`
    exact ⟨g, ⟨by simpa using hz.symm, rfl⟩, fun g' ⟨_, h_comp⟩ ↦ h_uniq g' h_comp⟩
  · -- the map on coefficients is the identity, by the triangle identity
    have h_triangle (x : F.obj (φ.obj A)) :
        F.map (a.counit.app (φ.obj A)) (F.map (φ.map (a.unit.app A)) x) = x := by
      simp [← F.map_comp_apply]
    exact bijective_iff_has_inverse.mpr ⟨fun x ↦ x, h_triangle, h_triangle⟩

end Comparison

end ComparisonDescent

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.EllAdicCohomology
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.HasAtlas.isChartCovered _root_.GRHReadable.New.Variety.IsChartCovered.prod _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsSeparatedFunctorTensorObjFunctorCommAlgType _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# ℓ-adic cohomology with its Galois action; finiteness and bijectivity from coefficients mod ℓ

`ℓ`-adic cohomology is defined as `Ext` on test rings, with coefficients in the Witt vectors of the
locally constant `𝔽_ℓ`-valued functions on the spectrum.

* `New.Variety.ellAdicCoeff`: the coefficient `ℤ_ℓ`; `New.Variety.ellAdicPull`: pull-back on
  cohomology, over `ℚ_ℓ`.
* `New.Variety.ellAdicCohom`, `New.Variety.ellAdicCohom.galoisAction`: cohomology of the base change
  to `Ω`, and the action of `Γ`.
* `New.Variety.exists_ellAdicCoeff_modShortExact_pow`,
  `New.Variety.exists_ellAdicCoeff_modShortExact`: reduction modulo `ℓ ^ k` and `ℓ`; completeness.
* `New.Variety.finite_H_ellAdicCoeff`, `New.Variety.IsCohomEquiv.bijective_ellAdicPull`: finiteness
  and bijectivity lift from `𝔽_ℓ`.

Notions from other files:
* `New.Variety.ModShortExact`: `ModShortExact a q` says that `0 → Φ → Φ → G → 0`, formed by
  multiplication by `a` and by `q`, is short exact.
* `New.Variety.TestRing`: The category of test rings (`New.Variety.IsTest`), as a full subcategory
  of commutative rings; `New.Variety.testIncl` is its inclusion functor.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits`, `Lib.PadicComparison.Completion` and
`Lib.PadicComparison.Primitive.ComparisonTheorem` for sources.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.LocallyConstant _root_.WittVector _root_.Function _root_.AddCommGrpCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Pi _root_.CategoryTheory.Pi

variable {ℓ : ℕ} [ThePrime ℓ] {n : ℕ} (R : CommRingCat)
  (Ω : Type) [CommRing Ω] [Algebra R Ω]
  (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]

/-! ### Definitions -/

/-! ### Comparison with finite coefficients -/

/-- There is an exact sequence `0 → ℤ_ℓ → ℤ_ℓ → W_k(𝔽_ℓ) → 0` of coefficients whose first map is
`ℓ ^ k`, where the third term is the locally constant functions with values in `W_k(𝔽_ℓ)`, the
Witt vectors of length `k`. -/
lemma exists_ellAdicCoeff_modShortExact_pow (k : ℕ) :
    ∃ q : ellAdicCoeff ⟶ locConstCoeff ⟨TruncatedWittVector ℓ k (ZMod ℓ)⟩,
      ModShortExact ↑(ℓ ^ k) q := by
  -- A truncated Witt vector of locally constant functions is a locally constant function with
  -- values in truncated Witt vectors (`unflip`); `q` is truncation followed by this.
  let C (A : TestRing) := LocallyConstant (PrimeSpectrum (testIncl.obj A)) (ZMod ℓ)
  let tr (A : TestRing) : WittVector ℓ (C A) →+
      LocallyConstant (PrimeSpectrum (testIncl.obj A)) (TruncatedWittVector ℓ k (ZMod ℓ)) :=
    .mk' (fun x ↦ unflip (truncate k x)) fun x y ↦ LocallyConstant.ext fun a ↦
      ((truncate k).comp (map (evalRingHom a : C A →+* ZMod ℓ))).map_add x y
  refine ⟨_,
    modShortExact_of_isReductionMod (q := .mk fun A ↦ AddCommGrpCat.ofHom (tr A)) fun A ↦ ?_⟩
  -- `W(C A)` has no `ℓ`-torsion (`h_torsion_free`), and the first `k` coordinates of a Witt vector
  -- vanish exactly when it is a multiple of `ℓ ^ k` (`h_coeff_iff`)
  obtain ⟨-, h_torsion_free, -, h_coeff_iff⟩ :=
    isReductionMod_constantCoeff_and_isCompleteTorsionFree (p := ℓ) (ZMod ℓ)
      (locConstAlg.obj (testIncl.obj A))
  -- to show: no `ℓ ^ k`-torsion, `tr A` is onto, and its kernel is the multiples of `ℓ ^ k`
  refine ⟨h_torsion_free.regular.pow k, fun y ↦ ?_, fun x ↦ Iff.trans ?_ (h_coeff_iff k x)⟩
  · obtain ⟨x, hx⟩ := truncate_surjective ℓ k (C A) y.flip
    exact ⟨x, congrArg unflip hx⟩
  · -- `tr A x = 0` says that the first `k` coordinates of `x` vanish
    have h_tr_zero : tr A x = 0 ↔ truncate k x = 0 := by
      simpa only [map_zero] using
        (⟨congrArg LocallyConstant.flip, congrArg unflip⟩ :
          tr A x = tr A 0 ↔ truncate k x = truncate k 0)
    exact h_tr_zero.trans (mem_ker_truncate k x)

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesRelFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

variable [HasFlatValues M] [HasFlatValues G] (x : TotalH M F) (y : TotalH N G) [HasFlatValues G']

/-! ### External products -/

attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.comp_of
/-- Pushing the first factor along `β` pushes the external product along `β ⊗ G`. -/
lemma TotalH.cup_comp_homClass_left (β : F ⟶ F') :
    cup (comp x (homClass (F := F') β)) y = comp (cup x y) (homClass (abTensor.map β G)) := by
  simp [cup, map_comp, comp_assoc_of_eq, mapExactFunctor_mk₀]

/-- Pushing the second factor along `γ` pushes the external product along `F ⊗ γ`. -/
lemma TotalH.cup_comp_homClass_right (γ : G ⟶ G') :
    cup x (comp y (homClass (F := G') γ)) = comp (cup x y) (homClass ((abTensor F).map γ)) := by
  -- `γ` sits between the classes of `y` and `x`; naturality moves it past the class of `x`.
  have h_flip (P : AbFunctor C) : (abTensor.obj P).map γ = (abTensor.flip.map γ).app P := rfl
  rw [cup, cup, map_comp_assoc, comp_assoc, map_homClass, h_flip M, h_flip F]
  exact congrArg (comp (map (abTensor.obj M) y)) (naturality (abTensor.flip.map γ) x).symm

variable {K : AbFunctor C} (μ : abTensor F G ⟶ K) (x : H M F a) (y : H N G b)

/-- On homogeneous classes, the external product of total classes followed by `μ` is
`New.Variety.cup`. -/
lemma TotalH.cup_of (h : b + a = n) :
    comp (cup (DirectSum.of (H M F) a x) (DirectSum.of (H N G) b y)) (homClass μ) =
      DirectSum.of (H ((abTensor.obj M).obj N) K) n (Variety.cup μ x y h) := by
  simp [cup, Variety.cup, h, push]

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.RelativeChains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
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

/-! ### Locally zero functors, locally bijective maps and the transfer -/

/-- Transfer. Let `f i : V' → V''` (`i` in a finite type `ι`), `p : V' → V` and `p' : V'' → V`
satisfy `f i ≫ p' = p`. Then there are `Q` and `m : ℤ[V'] → Q`, `l : Q → ℤ[V]`, `ν : Q → ℤ[V'']`
with `m ≫ l = ℤ[p]`, `m ≫ ν = ∑ i, ℤ[f i]` and `ν ≫ ℤ[p'] = card ι • l`. Moreover `l` is an
equivalence for every `F` for which the image of `p` is dense in `V` and `permutedPairs f p` is
dense in `V' ×_V V'`. Here `permutedPairs f p` consists of the pairs `(w, w')` whose tuples
`(f i w)ᵢ` and `(f i w')ᵢ` agree up to a permutation of `ι`. -/
lemma exists_transfer_map {ι : Type*} [Fintype ι] {f : ι → (V' ⟶ V'')} {p : V' ⟶ V} {p' : V'' ⟶ V}
    (h : ∀ i : ι, f i ≫ p' = p) :
    ∃ (Q : AbFunctor C) (m : freeAb.obj V' ⟶ Q) (l : Q ⟶ freeAb.obj V) (ν : Q ⟶ freeAb.obj V''),
      m ≫ l = freeAb.map p ∧
      m ≫ ν = ∑ i : ι, freeAb.map (f i) ∧
      ν ≫ freeAb.map p' = card ι • l ∧
      ∀ F : AbFunctor C, IsCohomDense F (Subfunctor.range p) →
        IsCohomDense F (permutedPairs f p) → IsCohomEquiv F (N' := Q) l := by
  -- Let `Q` be the quotient of `ℤ[V']` by the differences `[w] - [w']` over the pairs in `P`.
  -- On such a pair both `p` and `∑ i, [f i ·]` agree, so they factor through `Q`.
  let P : Subfunctor (cech p 1) := permutedPairs f p
  let d (j : Fin (1 + 1)) : freeAb.obj P.toFunctor ⟶ freeAb.obj V' :=
    freeAb.map (P.ι ≫ cech.proj p 1 j)
  let Q := abCoker (d 0 - d 1)
  let m : freeAb.obj V' ⟶ Q := abCoker.π (d 0 - d 1)
  have p_kills : (d 0 - d 1) ≫ freeAb.map p = 0 :=
    freeAb.hom_ext fun _ x ↦ sub_eq_zero.2 (congrArg of (x.val.property 0 1))
  have sum_kills : (d 0 - d 1) ≫ ∑ i, freeAb.map (f i) = 0 := by
    refine freeAb.hom_ext fun A ⟨x, e, he⟩ ↦ ?_
    have permute : ∑ i, of ((f i).app A (x.val 1)) = ∑ i, of ((f i).app A (x.val 0)) :=
      sum_equiv e _ _ fun i ↦ congrArg of (he i)
    -- Both values of the sum are the sum over `i` of `[f i ·]`, at the two points of the pair.
    have h_sums : (∑ i, freeAb.map (f i)).app A (of (x.val 0)) =
        (∑ i, freeAb.map (f i)).app A (of (x.val 1)) :=
      sum_app_apply.trans (sum_app_apply.trans permute).symm
    exact (map_sub ..).trans (sub_eq_zero.2 h_sums)
  let l : Q ⟶ freeAb.obj V := abCoker.desc (freeAb.map p) p_kills
  let ν : Q ⟶ freeAb.obj V'' := abCoker.desc (∑ i, freeAb.map (f i)) sum_kills
  refine ⟨Q, m, l, ν, rfl, rfl, ?_, fun F range_dense P_dense ↦ isCohomEquiv_of_locallyZero ?_ ?_⟩
  · -- Both sides agree after the epimorphism `m`.
    refine (cancel_epi (abCoker.π _)).1 ((Preadditive.sum_comp _ _ (freeAb.map p')).trans ?_)
    have h_ml : abCoker.π (d 0 - d 1) ≫ l = freeAb.map p := rfl
    simp [← freeAb.map_comp, h, h_ml]
  · -- The kernel of `l` is spanned by the `m ([x] - [y])` with `p x = p y`; these die on `P`.
    have diff_zero (c : C) (x y : V'.obj c) (hxy : p.app c x = p.app c y) :
        m.app c (of x) - m.app c (of y) ∈ locallyZero F Q c :=
      P_dense.of_preimage_le (pointMap ⟨![x, y], by simp_all⟩) fun _ _ hs ↦
        (eq_zero_iff _).2 ⟨of ⟨_, hs⟩, rfl⟩
    rintro c ⟨t⟩ ht
    exact relFreeAb.mem_of_map_eq_zero (U := ⊥) p m _ (diff_zero c) (by simp) t (congrArg _ ht)
  · -- The cokernel of `l` is spanned by the classes `[y]`; these die on the image of `p`.
    have gen_zero (c : C) (y : V.obj c) : (abCoker.π l).app c (of y) ∈ locallyZero F _ c :=
      range_dense.of_preimage_le (pointMap y) fun _ _ ⟨x, hx⟩ ↦
        (eq_zero_iff _).2 ⟨⟦of x⟧, congrArg of hx⟩
    exact fun c t ↦ t.induction_on (zero_mem _) (gen_zero c) (fun _ ↦ neg_mem) fun _ _ ↦ add_mem

namespace relFreeAb

/-- Excision: let u : V′ → V be a monomorphism, U′ = u⁻¹U, and u(V′) ∪ U dense in V for the
coefficient F. Then ℤ[V′]/ℤ[U′] → ℤ[V]/ℤ[U] induces bijections on Ext^n(·, F) for all n. -/
lemma excision (h : IsCohomDense F (Subfunctor.range u ⊔ U)) [m : Mono u]
    (h_pre : U' = U.preimage u) :
    IsCohomEquiv F (map u h_pre.le) := by
  -- By `shortExact_triple` the cokernel of the map is `ℤ[V] / ℤ[u(V') ∪ U]`, which is acyclic by
  -- density.
  subst h_pre
  exact (isCohomEquiv_iff_subsingleton (shortExact_triple u U).2).2
    ((isCohomEquiv_iff_subsingleton_rel _).1 h.isCohomEquiv)

end relFreeAb

end New.Variety

end RelativeChains

/-! ## Gluing relative classes over a finite cover and products of pairs -/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.CartesianMonoidalCategory _root_.Fin _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.LongExactSeq

variable {C : Type _} [Category C]
  {V X : C ⥤ Type 1} (U : Subfunctor V) {A B : Subfunctor V} (h : A ≤ B)

/-- For subfunctors `A`, `B` of `V` with `A ⊓ B = D`, the restriction and quotient maps form a short
exact sequence `0 → ℤ[D]/ℤ[U ∩ D] → ℤ[B]/ℤ[U ∩ B] → ℤ[B]/ℤ[(A ∪ U) ∩ B] → 0`. -/
lemma relFreeAb.shortExact_restrict_of_inf_eq {A B D : Subfunctor V} (hD : A ⊓ B = D) :
    ∃ w, ShortComplex.ShortExact ⟨restrict U (hD.ge.trans inf_le_right),
      map (𝟙 B.toFunctor) (U := A.preimage B.ι ⊔ U.preimage B.ι) le_sup_right, w⟩ := by
  -- This is `shortExact_triple` for the inclusion of `D` in `B`, whose image is `A ∩ B`.
  have h_range : range (homOfLe (hD.ge.trans inf_le_right)) = A.preimage B.ι := by
    delta toFunctor homOfLe
    aesop
  rw [← h_range]
  exact shortExact_triple ..

/-- Gluing on the union of the `W i`. Let `S` be a set of subfunctors of `V`, closed under
intersection, whose members `A` have `H^n(A, U ∩ A) = 0` for `n < d`, and let the `W i` lie in `S`.
On the union `⨆ i, W i`: a class of degree `n ≤ d` that restricts to zero on every `W i` is zero;
and classes `x i` in `H^d(W i, U ∩ W i)` that agree on the intersections `W i ⊓ W j` are the
restrictions of one class. -/
lemma relFreeAb.eq_zero_and_exists_glued_of_iSup {F : AbFunctor C} {d : ℕ}
    (S : Set (Subfunctor V)) (hS : InfClosed S)
    (h_vanish : ∀ A ∈ S, ∀ n < d, Subsingleton (H (relFreeAb (U.preimage A.ι)) F n)) {r : ℕ}
    (W : Fin r → Subfunctor V) (hW : ∀ i : Fin r, W i ∈ S)
    (x : ∀ i : Fin r, H (relFreeAb (U.preimage (W i).ι)) F d)
    (hx : ∀ i j : Fin r,
      H.map F (restrict U inf_le_left) d (x i) = H.map F (restrict U inf_le_right) d (x j)) :
    (∀ n ≤ d, ∀ {z : H (relFreeAb (U.preimage (iSup W).ι)) F n},
      (∀ i : Fin r, H.map F (restrict U (le_iSup W i)) n z = 0) → z = 0) ∧
    ∃ y : H (relFreeAb (U.preimage (iSup W).ι)) F d,
      ∀ i : Fin r, H.map F (restrict U (le_iSup W i)) d y = x i := by
  -- By induction on the number of the `W i`, for all families at once.
  induction r with
  | zero =>
    -- the empty union has no points, so its relative chains and all its cohomology are zero
    exact ⟨fun n _ z _ ↦ (H.subsingleton_of_id_eq_zero (hom_ext nofun) ..).elim z 0, 0, nofun⟩
  | succ r ih =>
    -- Uniqueness on the union of the `W i.succ ⊓ W 0` (the family of zero classes is
    -- compatible); uniqueness and a glued class `y` on the union `A` of the `W i.succ`.
    let A : Subfunctor V := ⨆ i : Fin r, W i.succ
    have hW_inter : ∀ i : Fin r, W i.succ ⊓ W 0 ∈ S := fun i ↦ hS (hW i.succ) (hW 0)
    -- `inj_inter`, `inj_old` and `ladder` keep their inferred types; written out, they time out.
    have inj_inter := (ih _ hW_inter 0 (by simp)).1
    obtain ⟨inj_old, y, hy⟩ := ih _ (fun i ↦ hW i.succ) _ fun i j ↦ hx i.succ j.succ
    -- `ladder`: restriction maps the long exact sequence of `A` in the larger union to that of
    -- `A ⊓ W 0` in `W 0`.
    have h_inter : A ⊓ W 0 = ⨆ i : Fin r, W i.succ ⊓ W 0 := iSup_min ..
    have ladder :=
      pull_hom_contravariant
        (shortExact_restrict_of_inf_eq U (inf_of_le_left (iSup_comp_le W succ) : A ⊓ iSup W = A)).2
        (shortExact_restrict_of_inf_eq U h_inter).2 (.id F)
        ⟨restrict U (iSup_mono (by simp)), restrict U (le_iSup W 0),
          map (homOfLe (le_iSup ..)) le_rfl, hom_ext, hom_ext⟩
    simp at ladder
    -- The relative terms of the two sequences agree, by excision.
    have h_exc : IsCohomEquiv F (map (homOfLe (le_iSup W 0))
        (U := A.preimage (Subfunctor.ι _) ⊔ U.preimage (Subfunctor.ι _)) le_rfl) := by
      refine excision _ (.of_top_le fun _ v _ ↦ ?_) rfl
      have hv : v.val ∈ (W 0).obj _ ∨ v.val ∈ A.obj _ := by
        simpa [A, exists_fin_succ] using v.property
      exact hv.imp (fun hv ↦ ⟨⟨_, hv⟩, rfl⟩) .inl
    refine ⟨fun n hn z hz ↦ ?_, ?_⟩
    · -- Diagram chase: `z` dies on `W 0` and on `A`, so it comes from a relative class; that
      -- class is zero by excision and the vanishing in degree `n - 1` below.
      refine ladder.rotate.eq_zero_of_delta_eq_zero (fun t ↦ ⟨0, sub_eq_zero.1 ?_⟩)
        (h_exc n).injective z (hz 0)
        (inj_old n hn fun i ↦
          (H.map_comp ..).symm.trans (by simpa [homOfLe_comp_homOfLe] using hz i.succ))
      -- The group of `A ⊓ W 0` in degree `n - 1 < d` is zero, as those of its pieces are.
      cases n with
      | zero => rfl
      | succ n => exact inj_inter n (by lia) fun i ↦ (h_vanish _ (hW_inter i) _ hn).elim ..
    · -- The glued class `y` and `x 0` agree on `A ⊓ W 0`, since they agree on its pieces; so a
      -- diagram chase gives `z` on the larger union that restricts to both.
      -- `+instances`, `using!`: the goal contains `map (𝟙 _) le_sup_right`, which is well typed
      -- only after unfolding instances, so `rw` and plain `simpa` fail on it.
      obtain ⟨z, hz, rfl⟩ :=
        ladder.exists_preimage (h_exc d).surjective (h_exc _).injective (x 0) y <|
          sub_eq_zero.1 <| inj_inter d le_rfl fun i ↦ by
            simpa +instances [← hy, contravariant, ← H.map_comp, sub_eq_zero] using! hx i.succ 0
      refine ⟨z, fun i ↦ ?_⟩
      induction i using Fin.cases with
      | zero => exact hz
      | succ i => simpa [homOfLe_comp_homOfLe] using (H.map_comp ..).trans (hy i)

/-- Let `S` be a set of subfunctors of `V`, closed under intersection, whose members `A` have
`H^n(A, U ∩ A) = 0` for `n < d`. Let finitely many `W i` lie in `S`, with the union of `U` and the
`W i` dense for `F`. Then classes `x i` in `H^d(W i, U ∩ W i)` that agree on the intersections
`W i ⊓ W j` are the restrictions of one class in `H^d(V, U)`. -/
lemma relFreeAb.exists_glued_class {r : ℕ} {F : AbFunctor C} {d : ℕ} (S : Set (Subfunctor V))
    (hS : InfClosed S)
    (h_vanish : ∀ A ∈ S, ∀ n < d, Subsingleton (H (relFreeAb (U.preimage A.ι)) F n))
    (W : Fin r → Subfunctor V) (hW : ∀ i : Fin r, W i ∈ S) (hd : IsCohomDense F (iSup W ⊔ U))
    (x : ∀ i : Fin r, H (relFreeAb (U.preimage (W i).ι)) F d)
    (hx : ∀ i j : Fin r,
      H.map F (restrict U inf_le_left) d (x i) = H.map F (restrict U inf_le_right) d (x j)) :
    ∃ y : H (relFreeAb U) F d, ∀ i : Fin r, H.map F (map (W i).ι le_rfl) d y = x i := by
  -- The classes glue on the union of the `W i`; excision and the density `hd` pass from the union
  -- to `V`.
  obtain ⟨-, z, hz⟩ := eq_zero_and_exists_glued_of_iSup U S hS h_vanish W hW x hx
  have h_dense : IsCohomDense F (Subfunctor.range (iSup W).ι ⊔ U) := by simpa using hd
  obtain ⟨y, rfl⟩ := (excision (iSup W).ι (U := U) h_dense rfl d).surjective z
  exact ⟨y, fun i ↦ by simpa [← H.map_comp] using hz i⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.PerfectAlgebras
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Perfect algebras, étale algebras over perfect rings, and constant Laurent polynomials

Fix a prime p (the class `ThePrime p`). An algebra is perfect when x ↦ x^p is bijective; for hp :
p = 0, `frobPow hp 1` is this map x ↦ x^p as a ring endomorphism, and O♭ denotes the tilt of the
ring of integers of ℂ_p. The file constructs perfections of quotients and perfected blow-up charts,
and it shows that étale algebras lift along surjections and are perfect over a perfect base in which
p = 0. It also proves that a Laurent polynomial that is a polynomial both in T and in T⁻¹ is
constant.

## Main definitions and results

* `New.Variety.perfectRing_monoidAlgebra`: O♭[G] is perfect when G is a module over the non-negative
  rationals.
* `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape`,
  `New.Variety.perfectRing_tensor`: if p = 0 in S, perfect S-algebras are closed under wide
  pushouts, so, for perfect S, under tensor products.
* `New.Variety.exists_perfection_quotient`: the perfection of B/t, for p = 0 in the base.
* `New.Variety.exists_perfect_blowup_charts`: for f, g in a perfect algebra B over a perfect ring
  with p = 0, perfected charts B₁ (where g ∣ f) and B₂ (where f ∣ g) form an exact sequence
  B → B₁ × B₂ → B₀ → 0; the proof splits Laurent polynomials by
  `New.Variety.surjective_toLaurent_add_invert`.
* `New.Variety.exists_etale_lift`: an étale algebra over a quotient of C lifts to an étale algebra
  over C.
* `New.Variety.perfectRing_of_etale`: an étale algebra over a perfect ring in which p = 0 is
  perfect.

Notions from other files:
* `New.Variety.PadicTest.tilt`: The functor from p-adic tests to commutative O^♭-algebras sending a
  test S to its tilt S^♭.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.AlmostDescent` for sources.
-/

noncomputable section

/-! ## Constant Laurent polynomials -/

namespace New.Variety

variable {p : ℕ}
/-!
## Perfect algebras, tensor products and blow-up charts

The category `New.Variety.PerfectAlg S` of perfect S-algebras, mostly for a ring S with p = 0. The
tilt of a p-adic test (`New.Variety.PadicTest`) is a perfect O♭-algebra.
-/

/-! ## Étale algebras over quotients and over perfect rings -/

section EtalePerfect

open _root_.Function _root_.Algebra _root_.RingHom _root_.Algebra.RingHom _root_.NeZero _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Algebra.FormallyUnramified _root_.RingHom.FormallyUnramified _root_.Algebra.Etale _root_.RingHom.Etale _root_.IsLocalization _root_.IsLocalization.Away

variable [ThePrime p] (C D : Type) [CommRing C] [CommRing D] [Algebra C D]

/-- Étale algebras lift along surjections: if C → D is onto and B is étale over D, then
B ≅ D ⊗_C T as D-algebras for some étale C-algebra T. -/
lemma exists_etale_lift (B : Type*) [CommRing B] [Algebra D B] [h_etale : Etale D B]
    (h_surj : Surjective (algebraMap C D)) :
    ∃ T : CommAlg C, Algebra.Etale C T ∧ Nonempty (D ⊗[C] T ≃ₐ[D] B) := by
  -- Lift a submersive presentation `P` of `B` of dimension `0` to a presentation `Q` over `C` and
  -- invert the Jacobian of `Q`; after base change to `D` the Jacobian is already a unit.
  algebraize [(algebraMap D B).comp (algebraMap C D)]
  obtain ⟨ι, σ, _, _, P : SubmersivePresentation D B ι σ, h_dim : P.dimension = 0⟩ :=
    (iff_isStandardSmoothOfRelativeDimension_zero.1 h_etale).1
  -- The coefficients of the relations of `P` come from `C`, so `P` has a model over `C`.
  have : P.HasCoeffs C := ⟨fun x _ ↦ h_surj x⟩
  let Q : PreSubmersivePresentation C (P.ModelOfHasCoeffs C) ι σ := P.1.ofHasCoeffs C
  let φ : D ⊗[C] P.ModelOfHasCoeffs C ≃ₐ[D] B := P.tensorModelOfHasCoeffsEquiv C
  -- `φ` sends the Jacobian of `Q` to that of `P`, a unit because `P` is submersive.
  have h_unit : IsUnit (φ (1 ⊗ₜ Q.jacobian)) := by
    let := Fintype.ofFinite σ
    classical
    -- `φ (1 ⊗ y)` is the value of the polynomial `y` at the generators of `B`.
    have hφ (y : MvPolynomial ι C) :
        φ (1 ⊗ₜ[C] algebraMap Q.Ring (P.ModelOfHasCoeffs C) y) = MvPolynomial.aeval P.val y :=
      (P.tensorModelOfHasCoeffsEquiv_tmul C 1 y).trans (by simp)
    have h_det : Q.jacobiMatrix.det = P.jacobianOfHasCoeffs C := rfl
    rw [Q.jacobian_eq_jacobiMatrix_det, hφ, h_det, P.aeval_jacobianOfHasCoeffs C]
    exact P.jacobian_isUnit
  refine ⟨.of _ (Localization.Away Q.jacobian), ?_, ⟨?_⟩⟩
  · -- Adjoining an inverse of the Jacobian adds one generator and one relation.
    let loc := PreSubmersivePresentation.localizationAway (Localization.Away Q.jacobian) Q.jacobian
    refine iff_isStandardSmoothOfRelativeDimension_zero.2
      ⟨_, _, _, inferInstance, ⟨loc.comp Q, ?_⟩, ?_⟩
    · simp [loc, algebraMap_isUnit, smul_def, -isUnit_map_iff]
    · grind [Presentation.dimension, Nat.card_sum]
  · -- Base change commutes with localisation, and localising at a unit changes nothing.
    have h_unit' : IsUnit ((1 : D) ⊗ₜ[C] Q.jacobian) := .of_map φ _ h_unit
    let e₁ : D ⊗[C] Localization.Away Q.jacobian ≃ₐ[D]
        Localization.Away ((1 : D) ⊗ₜ[C] Q.jacobian) :=
      tensorProductEquivTMulRight C D Q.jacobian (Localization.Away Q.jacobian)
    let e₂ : Localization.Away ((1 : D) ⊗ₜ[C] Q.jacobian) ≃ₐ[D] D ⊗[C] P.ModelOfHasCoeffs C :=
      (atUnit _ _ _ h_unit').symm.restrictScalars D
    exact e₁.trans (e₂.trans φ)

end EtalePerfect

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.DepthVanishing
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vanishing of Hodge cohomology with supports below the depth, and Zariski descent

* `New.Variety.depth_vanishing`: the abstract induction on a regular sequence.
* `New.Variety.DepthVanishing.subsingleton_of_isWeaklyRegular`: for a pair `c = (A, M)`, the
  cohomology of `h_c` relative to the locus `New.Variety.someUnitLocus f` where some `f i` is a unit
  vanishes below the depth of the ideal `(f)`.
* `New.Variety.hodge_vanishing_along_diagonal`: on a chart with étale coordinates `x_1, …, x_{2d}`
  and the ideal of the `x_i - x_{d+i}` (the diagonal), it vanishes in degrees below `d`.
* `New.Variety.isCohomEquiv_someUnitLocus_of_span_eq_top`,
  `New.Variety.hasZariskiDescent_hodgeCoeff`: for the unit ideal it vanishes in all degrees, which
  gives Zariski descent for Hodge cohomology.

`New.Variety.H N F n` is `Ext^n(N, F)` in functors to abelian groups, `New.Variety.relFreeAb U` is
`ℤ[V] / ℤ[U]` for `U ⊆ V`, and `New.Variety.hodgeCoeff` is the coefficient functor `(A, M) ↦ ⋀_A M`.

Notions from other files:
* `New.Variety.HodgeTest`: a test for Hodge cohomology over k, namely a commutative k-algebra A and
  a finite index set ι, standing for the pair (A, M) with M = A^ι.
* `New.Variety.reprBy`: the functor h_A = Hom(A,−) represented by the object A.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.RingTheory.Sequence _root_.MvPolynomial _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.RingHom _root_.IsLocalization.Away _root_.CategoryTheory.ConcreteCategory _root_.TrivSqZeroExt _root_.IsLocalizedModule _root_.LinearMap _root_.Localization _root_.CategoryTheory.Localization _root_.Fin

/-- Let `N` be an `R`-module, `B` an `R`-algebra and `a ∈ R`. The map `N ⊗ B → N ⊗ B[1/a]`, induced
by the localization of `B` at the image of `a`, becomes bijective after tensoring with `R[1/a]`. -/
lemma bijective_lTensor_lTensor_toAlgHom_away {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (N : Type*) [AddCommGroup N] [Module R N] (a : R) :
    Bijective
      (((IsScalarTower.toAlgHom R B (Away (algebraMap R B a))).toLinearMap.lTensor N).lTensor
        (Away a)) := by
  -- `F : N ⊗ B → R[1/a] ⊗ (N ⊗ B[1/a])` is a localization at `a`, and the map in question is
  -- its extension to `R[1/a] ⊗ (N ⊗ B)`.
  let g : B →ₗ[R] Away (algebraMap R B a) := (IsScalarTower.toAlgHom R B _).toLinearMap
  let F : N ⊗[R] B →ₗ[R] Away a ⊗[R] (N ⊗[R] Away (algebraMap R B a)) :=
    (TensorProduct.assoc R (Away a) N _).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.mk R (Away a) N 1) g
  have h_F_eq :
      (F.liftBaseChange (Away a)).restrictScalars R = (g.lTensor N).lTensor (Away a) := by
    ext
    simp [F, smul_tmul']
  rw [← h_F_eq, LinearMap.coe_restrictScalars]
  exact isBaseChange (.powers a) _ F

namespace New.Variety

variable {A k ι : Type} [CommRing A] [CommRing k] {c : HodgeTest k} {n d : ℕ} [Fintype ι]

/-- For a pair `c = (A, M)` and a family `(f_i)` in `A`, the subfunctor of h_c of the morphisms
`y : c ⟶ X` whose ring map `A → X.baseAlg` sends some `f_i` to a unit. -/
def someUnitLocus (f : ι → c.baseAlg) : Subfunctor (reprBy c) where
  obj _ := {y | ∃ i : ι, IsUnit (y.1.1 (f i))}
  map a _ := Exists.imp fun _ ↦ IsUnit.map a.1.1

/-- Depth vanishing. Let `H n` assign to each `A`-module an `A`-module such that every element of
every `H n M` is killed by a power of each element of `I`, and such that an `M`-regular `r` is
regular on `H n M` once `H m (M / r M)` vanishes for all `m < n`. If `I` contains a weakly
`M`-regular sequence `l` longer than `n`, then `H n M = 0`. -/
lemma depth_vanishing (H : ℕ → ModuleCat A → ModuleCat A) {I : Ideal A} {l : List A}
    (h_torsion : ∀ (n : ℕ) (M : ModuleCat A) (x : H n M), I ≤ (torsionOf A (H n M) x).radical)
    (h_regular : ∀ (n : ℕ) (M : ModuleCat A) (r : A), IsSMulRegular M r →
      (∀ m < n, Subsingleton (H m (ModuleCat.of A (QuotSMulTop r M)))) → IsSMulRegular (H n M) r)
    (h_le : ofList l ≤ I) (hn : n < l.length) (M : ModuleCat A) (h_weak : IsWeaklyRegular M l) :
    Subsingleton (H n M) := by
  induction l generalizing M n with
  | nil => simp at hn
  | cons r l ih =>
    -- By induction `H m (M / r)` vanishes for `m < n`, so `r` is regular on `H n M`;
    -- but `r ∈ I`, so a power of `r` kills each class.
    obtain ⟨hr_mem, hl_le⟩ : r ∈ I ∧ ofList l ≤ I := by simpa [span_singleton_le_iff_mem] using h_le
    obtain ⟨hr_reg, hl_reg⟩ := (isWeaklyRegular_cons_iff M r l).1 h_weak
    have h_quot : ∀ m < n, Subsingleton (H m (ModuleCat.of A (QuotSMulTop r M))) :=
      fun m hm ↦ ih hl_le (by grind) _ hl_reg
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨j, hj⟩ : ∃ j : ℕ, r ^ j ∈ torsionOf A (H n M) x := h_torsion n M x hr_mem
    exact ((h_regular n M r hr_reg h_quot).pow j).right_eq_zero_of_smul hj

/-- The flat algebras over a commutative ring `R`, as a property of commutative `R`-algebras. -/
abbrev flatAlgebras (R : Type) [CommRing R] : ObjectProperty (CommAlg R) :=
  fun B ↦ Module.Flat R B

/-- For a flat `R`-algebra `B` and `b ∈ B`, the maps from `B` to flat `R`-algebras that send `b`
to a unit. -/
def flatUnitLocus {R : Type} [CommRing R] (B : (flatAlgebras R).FullSubcategory)
    (b : B.1) : Subfunctor (reprBy B) where
  obj _ := {x | IsUnit (x.1.1 b)}
  map a _ := .map a.1.hom

/-- The localization `B[1/b]` of a flat `R`-algebra `B`, again a flat `R`-algebra. -/
abbrev flatAway {R : Type} [CommRing R] (B : (flatAlgebras R).FullSubcategory) (b : B.1) :
    (flatAlgebras R).FullSubcategory :=
  ⟨.of _ (Away b), B.2.trans ..⟩

/-- The localization map `B → B[1/b]`, as a member of `flatUnitLocus B b`. -/
abbrev flatToAway {R : Type} [CommRing R] (B : (flatAlgebras R).FullSubcategory) (b : B.1) :
    (flatUnitLocus B b).toFunctor.obj (flatAway B b) :=
  ⟨⟨⟨B.1.toAway b⟩⟩, algebraMap_isUnit b⟩

/-- `B[1/b]` represents the maps from a flat `R`-algebra `B` that send `b` to a unit: for every
flat `D`, composing with `B → B[1/b]` maps `Hom(B[1/b], D)` bijectively onto them. -/
lemma bijective_pointMap_flatToAway {R : Type} [CommRing R]
    (B : (flatAlgebras R).FullSubcategory) (b : B.1) (D : (flatAlgebras R).FullSubcategory) :
    Bijective ((pointMap (flatToAway B b)).app D) := by
  refine pointMap_bijective_of_existsUnique _ _ (fun D' y hy ↦ ?_) D
  -- the lift of `y` to `B[1/b]`, unique by the universal property of the localization
  refine ⟨⟨ofHom (liftAlgHom _ hy)⟩, by ext; exact lift_eq b hy _, ?_⟩
  rintro χ rfl
  ext
  simp [Algebra.algHom]

/-- For a pair `c`, consider the comma category of pairs `(S, s)` of a type `S` and a map
`s : S → (c ⟶ d)` to the points of h_c at some `d`. This is the subfunctor of `(S, s) ↦ S` of the
`t ∈ S` whose ring map `s t` sends `g` to a unit. -/
def commaUnitLocus (g : c.baseAlg) :
    Subfunctor (Comma.fst (𝟭 Type) (coyoneda.obj ⟨c⟩) ⋙ uliftFunctor) where
  obj X := {t | IsUnit ((X.hom t.1).1 g)}
  map a _ h := congr(IsUnit (($a.w _).1 g)).mpr (h.map a.right.1.1)

/-- Let `Q` be a closed class (it holds for zero functors and has two-out-of-three along short
exact sequences whose first term lies in `Q`) of functors on the comma category of pairs `(S, s)`,
and let `Q` contain `ℤ[commaUnitLocus g]` for every `g`. Then `Q` contains `relFreeAb` of the
union of the loci `commaUnitLocus (f i)`. -/
lemma IsClosedClass.relFreeAb_iSup_commaUnitLocus {f : ι → c.baseAlg}
    (Q : (Comma (𝟭 Type) (coyoneda.obj ⟨c⟩) ⥤ Ab.{1}) → Prop) (hQ : IsClosedClass Q)
    (h_freeAb : ∀ g : c.baseAlg, Q (freeAb.obj (commaUnitLocus g).toFunctor)) :
    Q (relFreeAb (iSup (commaUnitLocus ∘ f))) := by
  have h_inf (g g' : c.baseAlg) :
      commaUnitLocus (g * g') = commaUnitLocus g ⊓ commaUnitLocus g' := by
    aesop (add simp commaUnitLocus)
  have h_range_inf : ∀ W ∈ Set.range (commaUnitLocus (c := c)),
      ∀ W' ∈ Set.range (commaUnitLocus (c := c)), W ⊓ W' ∈ Set.range (commaUnitLocus (c := c)) := by
    rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
    exact ⟨g * g', h_inf g g'⟩
  have h_union : Q (freeAb.obj (iSup (commaUnitLocus ∘ f)).toFunctor) :=
    hQ.freeAb_iSup (.range commaUnitLocus) (Set.forall_mem_range.2 h_freeAb) h_range_inf (by simp)
  have h_one (X : Comma (𝟭 Type) (coyoneda.obj ⟨c⟩)) : ∀ t, t ∈ (commaUnitLocus 1).obj X := by
    simp [commaUnitLocus]
  have h_ambient : Q (freeAb.obj (Comma.fst (𝟭 Type) (coyoneda.obj ⟨c⟩) ⋙ uliftFunctor)) :=
    hQ.freeAb_of_bijective (commaUnitLocus 1).ι
      (fun X ↦ (Equiv.subtypeUnivEquiv (h_one X)).bijective)
      (h_freeAb 1)
  obtain ⟨_, h_exact⟩ := relFreeAb.shortExact (iSup (commaUnitLocus ∘ f))
  obtain ⟨-, h_two_of_three⟩ := hQ
  exact (h_two_of_three _ h_exact h_union).mp h_ambient

/-- The first `d` variables of a polynomial ring in `d + e` variables form a weakly regular
sequence. -/
lemma isWeaklyRegular_X_castAdd (e : ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin (d + e)) k)
      (List.ofFn (X (R := k) ∘ castAdd (n := d) e)) := by
  refine ⟨fun i hi_len ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem ..).mpr fun q hq ↦ ?_⟩
  have hi : i < d + e := by grind
  have h_vars : {r : MvPolynomial (Fin (d + e)) k |
      r ∈ (List.ofFn (X (R := k) ∘ castAdd (n := d) e)).take i} =
      X '' castAdd e '' {j : Fin d | j < i} := by
    grind -ring -linarith [List.mem_take_iff_getElem]
  -- Membership in the ideal of the variables below `i` is read off the monomials, and
  -- multiplying by the `i`-th variable does not change the exponents below `i`.
  rw [smul_eq_mul, mul_top, ofList, h_vars, mem_ideal_span_X_image] at hq ⊢
  intro m hm
  have h_mem : Finsupp.single ⟨i, hi⟩ 1 + m ∈
      ((List.ofFn (X (R := k) ∘ castAdd (n := d) e))[i] • q).support := by
    simp_all
  exact (hq _ h_mem).imp (by grind -linarith [Finsupp.add_apply])

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.GrothendieckSymbol
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Grothendieck's symbol [dT/T], cut-out loci and Hodge classes of points

Let `k` be a field (of characteristic zero for `symbolClass_succ`). Spaces are functors `X` from
`k`-algebras to sets. `New.Variety.HodgeH (relFreeAb U) d` is the Hodge cohomology of `X` relative
to a subfunctor `U`, and `New.Variety.offPoints s` is the complement of a set `s` of `k`-points;
`ComesFromPoints s K x` says that `x ∈ X(K)` is the image of some `z ∈ s`. Grothendieck's symbol
`New.Variety.symbolClass` is a class in the Hodge cohomology of affine d-space relative to the
complement of the origin. `[dg / g]` denotes its pull-back along a tuple of functions `g`.

## Main definitions and results

* `New.Variety.CutsOutLocus X P x f` says that the elements `f i` of `R` cut out the locus of
  `Spec R` where the point `x` of `X(R)` satisfies `P`.
* `New.Variety.symbolClass`: the class, given by the cocycle (v, l_1, …, l_d) ↦ det(l) · dT(v).
* `New.Variety.symbolClass_transformation`: the transformation law between the pull-backs along two
  tuples.
* `New.Variety.symbolClass_succ`: the class in degree d + 1 restricts to the product of the classes
  in degrees d and 1.
* `New.Variety.IsPointSum`: near each `z ∈ s`, a relative class is `n z • [dg / g]` for functions
  `g` that cut out `z`; `New.Variety.pointClass` is the image of a chosen class of multiplicity `1`.
* `New.Variety.IsPointSum.map_eq_smul_pointClass`, `New.Variety.IsPointSum.map_eq_sum_pointClass`:
  on a separated `X`, a class with support in a finite set `s` and multiplicities `n` maps to
  `∑ z ∈ s, n z • pointClass d z`. The proof is by excision for one point and by Mayer–Vietoris for
  several.

Notions from other files:
* `New.Variety.unimodular`: The subfunctor of affine d-space of vectors whose entries generate the
  unit ideal.
* `New.Variety.pointMap`: The map Hom(A, −) → Y given by a point y of Y(A) (Yoneda).
* `New.Variety.IsSeparatedFunctor`: X is separated: for x, y in X(A) there is an ideal J of A such
  that φ: A → B makes x and y equal exactly when φ kills J.
* `New.Variety.HodgeTest`: a test for Hodge cohomology over k, namely a commutative k-algebra A and
  a finite index set ι, standing for the pair (A, M) with M = A^ι.
* `New.Variety.HodgeTest.sqZeroExt`: The functor sending a pair (A, M) to the square-zero extension
  A ⊕ M, as a k-algebra.
* `New.Variety.hodgeCoeff`: The functor (A, M) ↦ ⋀_A M to abelian groups, the coefficients.
* `New.Variety.EtaleChart`: A chart of X: a k-algebra R with finitely many étale coordinates and a
  point of X(R) that embeds Spec R as an open subfunctor (its image is `a.locus`).
* `New.Variety.HodgeH`: Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q
  from (A, M) ↦ N(A ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` and
`Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Functions cutting out a locus of points, and its complement

* `New.Variety.CutsOutLocus.preimage_fieldLocus_not`: the locus where `P` fails at every field point
  pulls back to the locus where `g` is a unimodular vector.
-/

section LocusEquations

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.RingHom _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Ideal _root_.Ideal

variable {k : Type} [Field k] {X : CommAlg k ⥤ Type 1} {d : ℕ} {R K : CommAlg k}

/-- Let `ζ : R ⟶ k` be a `k`-point of `Spec R` and `φ : R ⟶ K` a map of `k`-algebras. If the
kernel of `ζ` lies in the kernel of `φ`, then `φ` is `ζ` followed by the structure map `k ⟶ K`. -/
lemma eq_comp_structureMap_of_ker_le {ζ : R ⟶ CommAlgCat.of k k} {φ : R ⟶ K}
    (h_ker : ker ζ.hom ≤ ker φ.hom) :
    φ = ζ ≫ structureMap := by
  ext r
  -- `r - ζ r` lies in the kernel of `ζ`, hence in that of `φ`
  have h_zero : φ (r - algebraMap k R (ζ r)) = 0 := mem_ker.mp (h_ker (by simp))
  simpa [sub_eq_zero] using h_zero

/-- The elements `f i` of `R` cut out the locus where the point `x` of `X(R)` satisfies `P`: a map
`α : R ⟶ C` kills every `f i` exactly when the image of `x` in `X(C)` satisfies `P`. -/
def CutsOutLocus (X : CommAlg k ⥤ Type 1) (P : (K : CommAlg k) → X.obj K → Prop) (x : X.obj R)
    (f : Fin d → R) : Prop :=
  ∀ (C : CommAlg k) (α : R ⟶ C), span (Set.range f) ≤ ker α.hom ↔ P C (X.map α x)

section OffPoints

variable {x : X.obj K} {s : Set (X.obj (CommAlgCat.of k k))}

/-- Let `X` be separated, `K` a field and `s` a set of `k`-points of `X`. A point `x` of `X(K)`
lies in `offPoints s`, the points none of whose images in fields comes from `s`, exactly when `x`
itself is not the image of a point of `s`. -/
lemma mem_offPoints_iff [IsSeparatedFunctor X] (hK : IsField K) :
    x ∈ offPoints s K ↔ ¬ComesFromPoints (X := X) s K x := by
  constructor
  · -- take the identity map of the field `K`
    intro hx
    simpa [X.map_id_apply] using hx K (𝟙 K) hK
  · rintro hx C φ hC ⟨z, hz, h_eq⟩
    -- `x` and the image of `z` differ over the field `K`; as `X` is separated, they stay
    -- different in the field `C`
    have hx_ne : x ≠ X.map structureMap z := fun h_eq_z ↦ hx ⟨z, hz, h_eq_z⟩
    have h_ne : X.map φ x ≠ X.map φ (X.map structureMap z) :=
      mem_offDiagonal_of_ne hK hx_ne C φ hC
    exact h_ne (h_eq.trans (map_map_structureMap φ z).symm)

end OffPoints

section CutsOut

variable {g : Fin d → R} {x : X.obj R} {P : (K : CommAlg k) → X.obj K → Prop}

/-- If `g` cuts out the locus where `x` satisfies `P`, then the preimage in `Spec R` of the locus
where `P` fails at every field point is the locus where the `g i` generate the unit ideal. -/
lemma CutsOutLocus.preimage_fieldLocus_not (h : CutsOutLocus X P x g) :
    (fieldLocus fun (K : CommAlg k) (y : X.obj K) ↦ ¬P K y).preimage (pointMap x) =
      unimodular.preimage (pointMap ⟨g⟩) := by
  ext C ⟨φ⟩
  -- Both sides say that no map `ψ` from `C` to a field kills the image of the ideal of the `g i`.
  have h_left : ⟨φ⟩ ∈ ((fieldLocus fun (K : CommAlg k) (y : X.obj K) ↦ ¬P K y).preimage
        (pointMap x)).obj C ↔
      ∀ (K : CommAlg k) (ψ : C ⟶ K), IsField K → ¬span (range g) ≤ ker (φ ≫ ψ).hom := by
    refine forall₃_congr fun K ψ _ ↦ ?_
    rw [h K (φ ≫ ψ), X.map_comp_apply]
    rfl
  have h_right : ⟨φ⟩ ∈ (unimodular.preimage (pointMap ⟨g⟩)).obj C ↔
      (span (range g)).map φ.hom = ⊤ := by
    rw [map_span, ← range_comp]
    rfl
  rw [h_left, h_right, map_eq_top_iff_forall_isField]

end CutsOut

end LocusEquations

/-!
## Grothendieck's symbol [dT/T] and its product formula

A point v of (A ⊕ M)^d off the origin has a witness: a linear form l ∈ A^d with value 1 on the
A-part of v (`New.Variety.jouanolouRel`). Points with several witnesses turn cocycles into relative
classes. The cocycle condition and the product formula are Laplace expansions
(`New.Variety.sum_minor_eq_mul_det`).

* `New.Variety.symbolClass_one`: in degree 1 the class is the boundary of dT/T.
-/

/-! ## Point classes, excision and classes supported at finitely many points -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.Kunneth
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.IsCohomEquiv end GRHReadable.New.Variety.IsCohomEquiv
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Künneth formula: Hodge classes on X × X are sums of external products

The Künneth formula for Hodge cohomology `New.Variety.HodgeH`, in the weak form that the fixed-point
formula needs: cross products span.

* `New.Variety.kunneth`: over a field of characteristic 0, if `X` has an atlas, every class on
  `X × X` is a sum of cross products of classes on `X`.

Hodge cohomology is an Ext group in functors on pairs `(A, M)`, where `M` is a finite free
`A`-module (`New.Variety.HodgeTest`). It is taken from `(A, M) ↦ ℤ[X(A ⊕ M)]` to the exterior
algebra `(A, M) ↦ ⋀ M` (`New.Variety.hodgeCoeff`).

The proof first treats a product of two represented functors through the Leray–Hirsch map. It then
passes to the general case by dévissage in each factor.

Notions from other files:
* `CategoryTheory.Functor.mulPairing`: For a functor Φ to k-algebras with underlying functor F to
  abelian groups, the pairing F ⊗ F → F given by multiplication.
* `New.Variety.exteriorAlg`: The functor sending a pair (A, M) to the exterior algebra ⋀_A M, as a
  k-algebra.
* `New.Variety.lerayHirsch`: For an exact functor Φ and classes θ_i in Ext^{d_i}(ΦG, F), the map
  w ↦ Σ θ_i∘Φ(w_i) from finitely supported families in total Ext(S, G) to total Ext(ΦS, F).
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.abTensor`: The pointwise tensor product over ℤ of two functors from C to abelian
  groups, as a bifunctor.
* `New.Variety.H`, `New.Variety.TotalH`: The group Ext^n(N, F) in functors to abelian groups, and
  the direct sum of these groups over n.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.Function _root_.Finsupp _root_.AddSubmonoid _root_.Module _root_.Basis _root_.Module.Basis _root_.Algebra.TensorProduct _root_.CommAlgCat _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.TensorProduct.Eqv _root_.GRHReadable.Finset _root_.Finset

/-- Coordinates for the classes on the functor represented by a test `a`: they all have degree `0`
and are the forms on `a` (`New.Variety.TotalH.sectionEquiv`), here written in the basis
`a.formBasis` of the forms, reindexed by `g` and with its vectors multiplied by the signs `η`. -/
noncomputable def formCoord {k : Type} [Field k] (a : HodgeTest k) {I : Type}
    (g : Finset a.Index ≃ I) (η : I → ℤˣ) :
    (I →₀ a.baseAlg) ≃+ TotalH (freeAb (reprBy a)) hodgeCoeff :=
  a.formBasis.reindex g
    |>.groupSMul η
    |>.repr.symm.toAddEquiv.trans (.trans (.symm .ulift) (sectionEquiv hodgeCoeff a))

/-- For a basis `b` over `k` of the forms on a test `c`, the `k`-linear isomorphism from families,
indexed by `b`, of families of elements of the ring `A'` of `c'` indexed by subsets of the index set
of `c'`, to families of elements of `A' ⊗ A` indexed by pairs of subsets: each vector of `b` is
expanded in the basis `c.formBasis` of the forms on `c`, over the ring `A` of `c`, indexed by
subsets of the index set of `c`. -/
noncomputable def formTensor {k : Type} [Field k] (c c' : HodgeTest k) {J : Type}
    [DecidableEq J] (b : Basis J k (_root_.ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg))) :
    (J →₀ Finset c'.Index →₀ c'.baseAlg) ≃ₗ[k]
      Finset c'.Index × Finset c.Index →₀ c'.baseAlg ⊗[k] c.baseAlg :=
  (equivFinsuppOfBasisRight (M := Finset c'.Index →₀ c'.baseAlg) b).symm ≪≫ₗ
    (c.formBasis.repr.restrictScalars k).lTensor _ ≪≫ₗ finsuppTensorFinsupp ..

/-- The cross product of two forms is their product. Let `l : c' ⟶ p` and `q : c ⟶ p` be maps of
tests, `x` a form on `c'` and `y` a form on `c`, read as classes of degree `0` on the represented
functors (`sectionEquiv`). The product of these classes, pulled back to `ℤ[h_p]` along the point
`(l, q)` of `h_c' × h_c`, is the class of the product of the images of `x` and `y` on `p`. -/
lemma pullbackAlong_cross_sectionEquiv {k : Type} [Field k] {c c' p : HodgeTest k}
    (l : c' ⟶ p) (q : c ⟶ p) (x : _root_.ExteriorAlgebra c'.baseAlg (c'.Index → c'.baseAlg))
    (y : _root_.ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    pullbackAlong
        (freeAb.map (pointMap (Y := reprBy c' ⊗ reprBy c) (⟨l⟩, ⟨q⟩)) ≫ freeAb.prod _ _)
        (TotalH.comp
          (TotalH.map (abTensor.flip (freeAb (reprBy c))) (sectionEquiv hodgeCoeff c' ⟨x⟩))
          (homClass ((abTensor hodgeCoeff).map ((homReprEquiv c hodgeCoeff).symm ⟨y⟩) ≫
            exteriorAlg.mulPairing))) =
      sectionEquiv hodgeCoeff p ⟨exteriorMap l.snd x * exteriorMap q.snd y⟩ := by
  let f : freeAb (reprBy c') ⟶ hodgeCoeff := (homReprEquiv c' hodgeCoeff).symm ⟨x⟩
  let g : freeAb (reprBy c) ⟶ hodgeCoeff := (homReprEquiv c hodgeCoeff).symm ⟨y⟩
  -- All classes have degree zero, so the left side is the class of one morphism.
  change pullbackAlong _ (TotalH.comp (TotalH.map (abTensor.flip _) (homClass f)) _) =
    homClass ((homReprEquiv p hodgeCoeff).symm _)
  rw [map_homClass, ← homClass_comp, ← homClass_comp]
  refine congrArg homClass ((AddEquiv.eq_symm_apply _).mpr ?_)
  -- By Yoneda it corresponds to the product of the values of `f` at `l` and of `g` at `q`.
  have hf : f p (.of ⟨l⟩) = ⟨exteriorMap l.snd x⟩ := FreeAbelianGroup.lift_apply_of ..
  have hg : g p (.of ⟨q⟩) = ⟨exteriorMap q.snd y⟩ := FreeAbelianGroup.lift_apply_of ..
  change exteriorAlg.mulPairing p (f p (.of ⟨l⟩) ⊗ₜ g p (.of ⟨q⟩)) = _
  rw [hf, hg]
  rfl

/-- Some basis `b` over `k` of the forms on a test `c = (A, I)` (the exterior algebra `⋀_A A^I`) has
the Leray–Hirsch property: for every test `c'`, the Leray–Hirsch map for `Φ = – ⊗ ℤ[h_c]` and the
classes `θ j` (the product with the form `b j`, read as a class of degree `0` on `h_c`) is bijective
at `ℤ[h_c']`. So the products with the `b j` give all classes on the product of the functors `h_c'`
and `h_c` represented by `c'` and `c`, each in one way. -/
lemma exists_basis_forms_lerayHirsch {k : Type} [Field k] (c : HodgeTest k) :
    ∃ J : Type, ∃ b : Basis J k (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)),
      ∀ c' : HodgeTest k,
      Bijective
        (lerayHirsch (Φ := abTensor.flip (freeAb (reprBy c)))
          (fun j : J ↦
            mk₀
              ((abTensor _).map ((homReprEquiv c hodgeCoeff).symm ⟨b j⟩) ≫ exteriorAlg.mulPairing))
          (freeAb (reprBy c'))) := by
  classical
  -- The product of the functors represented by `c'` and `c` is represented by
  -- `p = (A' ⊗ A, M' ⊕ M)` (index sets added), and the classes on a represented functor are the
  -- forms (`sectionEquiv`). So the claim is that the forms on `p` are the tensor product of the
  -- forms on `c'` and on `c`.
  let b : Basis (ofVectorSpaceIndex k c.baseAlg × Finset c.Index) k
      (_root_.ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :=
    (ofVectorSpace k c.baseAlg).smulTower c.formBasis
  refine ⟨ofVectorSpaceIndex k c.baseAlg × Finset c.Index, b, fun c' ↦ ?_⟩
  let p : HodgeTest k := ⟨c'.baseAlg ⊗ c.baseAlg, c'.Index ⊕ₗ c.Index⟩
  let l : c' ⟶ p := ⟨ofHom includeLeft, semilinearOfBasis _ fun i ↦ Pi.single (.inl i) 1⟩
  let q : c ⟶ p := ⟨ofHom includeRight, semilinearOfBasis _ fun i ↦ Pi.single (.inr i) 1⟩
  have hl (i : c'.Index) : l.snd (Pi.single i 1) = Pi.single (Sum.inl i) 1 :=
    semilinearOfBasis_single ..
  have hq (i : c.Index) : q.snd (Pi.single i 1) = Pi.single (Sum.inr i) 1 :=
    semilinearOfBasis_single ..
  -- `p` is the coproduct of `c'` and `c`: a map from `p` is a ring map from the tensor product and
  -- the images of the basis vectors.
  let z : (reprBy c' ⊗ reprBy c) p := (⟨l⟩, ⟨q⟩)
  have h_coprod (B : HodgeTest k) : Bijective (pointMap z B) := by
    refine (bijective_iff_existsUnique _).2 fun ⟨⟨f⟩, ⟨g⟩⟩ ↦ ?_
    -- `χ` is the ring map out of `A' ⊗ A` with the two given restrictions.
    obtain ⟨χ, ⟨hχ_left, hχ_right⟩, hχ_unique⟩ := existsUnique_tensor_desc f.fst g.fst
    let v : p.Index → B.Index → B.baseAlg :=
      Sum.elim (fun i ↦ f.snd (Pi.single i 1)) fun i ↦ g.snd (Pi.single i 1)
    let φ : p ⟶ B := ⟨χ, semilinearOfBasis _ v⟩
    have hφ (j : p.Index) : φ.snd (Pi.single j 1) = v j := semilinearOfBasis_single ..
    have hφ_left : l ≫ φ = f :=
      HodgeTest.hom_ext hχ_left fun i ↦ (congrArg φ.snd (hl i)).trans (hφ _)
    have hφ_right : q ≫ φ = g :=
      HodgeTest.hom_ext hχ_right fun i ↦ (congrArg φ.snd (hq i)).trans (hφ _)
    refine ⟨⟨φ⟩, Prod.ext (congrArg ULift.up hφ_left) (congrArg ULift.up hφ_right), ?_⟩
    rintro ⟨ψ⟩ ⟨⟩
    refine congrArg ULift.up (HodgeTest.hom_ext (hχ_unique _ ⟨rfl, rfl⟩) ?_)
    rintro (i | i)
    · exact ((hφ (.inl i)).trans (congrArg ψ.snd (hl i))).symm
    · exact ((hφ (.inr i)).trans (congrArg ψ.snd (hq i))).symm
  -- So pulling back along `ℤ[h_p] → ℤ[h_c' × h_c] → ℤ[h_c'] ⊗ ℤ[h_c]` is bijective on classes.
  let π :
      freeAb.obj (reprBy p) ⟶ (abTensor.obj (freeAb.obj (reprBy c'))).obj (freeAb.obj (reprBy c)) :=
    freeAb.map (isoOfAppBijective (pointMap z) h_coprod).hom ≫ freeAb.prod ..
  -- Up to a sign `ε`, the basis of the forms on `p` consists of the products of basis forms.
  have h_wedge (S : Finset c'.Index) (T : Finset c.Index) :
      ∃ η : ℤˣ,
        exteriorMap l.snd (c'.formBasis S) * exteriorMap q.snd (c.formBasis T) =
          η • p.formBasis (S.disjSum T) := by
    have h_left : exteriorMap l.snd (c'.formBasis S) = p.formBasis (S.map .inl) :=
      exteriorMap_formBasis l (.sumLexInl ..) hl S
    have h_right : exteriorMap q.snd (c.formBasis T) = p.formBasis (T.map .inr) :=
      exteriorMap_formBasis q (.sumLexInr ..) hq T
    have h_disjoint : Disjoint (S.map .inl) (T.map .inr) := disjoint_map_inl_map_inr S T
    have h_union : (S.map .inl).disjUnion (T.map .inr) h_disjoint = S.disjSum T := by aesop
    rw [h_left, h_right, ← h_union]
    exact ⟨_, ExteriorAlgebra.basis_mul_of_disjoint (I := p.Index) _ ⟨_, rfl⟩ ⟨_, rfl⟩ h_disjoint⟩
  choose ε hε using h_wedge
  -- In the coordinates `formCoord` for classes on represented functors, the map becomes the
  -- isomorphism `formTensor c c' b`.
  refine ((of_isIso π).bijective_pullbackAlong.of_comp_iff' _).mp
    ((bijective_iff_of_comm_sq ?_ (mapRange.addEquiv (formCoord c' 1 1)).bijective
        (formCoord p sumEquiv.toEquiv (uncurry ε)).bijective).mp (formTensor c c' b).bijective)
  -- Both sides are additive: check the square on `r • (form S)` placed at the index `(i, T)`.
  refine curryAddEquiv.surjective.forall.mpr fun w ↦ w.induction_linear (by simp [map_zero])
    (fun u v hu hv ↦ by simp_all only [map_add, Function.comp_apply]) fun ⟨⟨i, T⟩, S⟩ r ↦ ?_
  have h_source :
      mapRange.addEquiv (formCoord c' 1 1) (curryAddEquiv (single ((i, T), S) r)) =
        single (i, T) (sectionEquiv hodgeCoeff c' ⟨r • c'.formBasis S⟩) := by
    simp [formCoord, groupSMul, -map_smul]
    rfl
  have h_index : p.formBasis.reindex sumEquiv.toEquiv (S, T) = p.formBasis (S.disjSum T) :=
    Basis.reindex_apply _ _ _
  have h_target :
      formCoord p sumEquiv.toEquiv (uncurry ε)
          (formTensor c c' b (curryAddEquiv (single ((i, T), S) r))) =
        sectionEquiv hodgeCoeff p ⟨r ⊗ₜ[k] i.val • ε S T • p.formBasis (S.disjSum T)⟩ := by
    simp [formCoord, formTensor, b, groupSMul, h_index]
    rfl
  -- The product of the two forms, both carried to `p`, is the form on the right.
  have h_scalar : l.fst r * q.fst i.val = r ⊗ₜ[k] i.val := (tmul_mul_tmul ..).trans (by simp)
  rw [Function.comp_apply, h_source, h_target, lerayHirsch_single, ← h_scalar, ← hε,
    ← smul_mul_smul_comm]
  refine (pullbackAlong_cross_sectionEquiv l q _ (b (i, T))).trans ?_
  rw [smulTower_apply, exteriorMap_smul, exteriorMap_smul, ofVectorSpace_apply_self]
  rfl

/-- Moving an endomorphism `ρ` of the coefficients across a cross product. Let `μ : F ⊗ F → F` be a
pairing for which `ρ` on the second factor has the same effect as `ρ` on the first. Then the product
of a class `x` on `N` with `g = f ≫ ρ` is the product of `x` pushed along `ρ` with `f`. The left
side is written through the functor `N ⊗ –` and the right side through `– ⊗ M`. -/
lemma cross_comp_eq_comp_cross {C : Type 1} [Category C] {M N F : AbFunctor C}
    [HasFlatValues M] [HasFlatValues N] [HasFlatValues F] (μ : abTensor F F ⟶ F) (ρ : F ⟶ F)
    (h_balanced : (abTensor F).map ρ ≫ μ = (abTensor.flip F).map ρ ≫ μ) {f g : M ⟶ F}
    (h_factor : g = f ≫ ρ) {a : ℕ} (x : H N F a) :
    TotalH.comp (TotalH.map (abTensor N) (homClass g))
        (H.push ((abTensor.flip.obj F).obj N) μ a (x.mapExactFunctor (abTensor.flip F))).toTotalH =
      TotalH.comp (TotalH.map (abTensor.flip M) (TotalH.comp x.toTotalH (homClass ρ)))
        (homClass ((abTensor F).map f ≫ μ)) := by
  subst h_factor
  -- The two morphisms `F ⊗ M → F` agree by `h_balanced` and the bifunctoriality of `⊗`.
  have h_morphism :
      (abTensor.flip.map (f ≫ ρ)).app F ≫ μ =
        (abTensor.flip M).map ρ ≫ (abTensor F).map f ≫ μ :=
    calc (abTensor.flip.map (f ≫ ρ)).app F ≫ μ
        = (abTensor F).map f ≫ (abTensor F).map ρ ≫ μ := by simp
      _ = (abTensor F).map f ≫ (abTensor.flip F).map ρ ≫ μ := by rw [h_balanced]
      _ = (abTensor.flip M).map ρ ≫ (abTensor F).map f ≫ μ := by simp
  -- The image of `x` is natural in the second factor.
  have h_natural :
      TotalH.comp (TotalH.map (abTensor.flip M) x.toTotalH)
          (homClass ((abTensor.flip.map (f ≫ ρ)).app F)) =
        TotalH.comp (homClass ((abTensor N).map (f ≫ ρ)))
          (TotalH.map (abTensor.flip F) x.toTotalH) :=
    naturality (abTensor.flip.map (f ≫ ρ)) x.toTotalH
  rw [map_comp_assoc, map_homClass, map_homClass, ← homClass_comp, ← h_morphism, homClass_comp,
    TotalH.comp_assoc_of_sq h_natural, map_of]
  exact congrArg _ (of_comp_homClass _).symm

/-- The first factor of the Künneth formula, for a represented second factor. Let `N` be a functor
that lies in every closed class (`New.Variety.IsClosedClass`) containing the represented functors
(`h_devissage`), and let `θ` be the products with a basis of the classes of each degree on `N`.
Then the Leray–Hirsch map of `θ` for `Φ = N ⊗ –` is bijective at every represented functor. -/
lemma bijective_lerayHirsch_reprBy {k : Type} [Field k] [CharZero k]
    {N : AbFunctor (HodgeTest k)} [HasFlatValues N]
    (h_devissage : ∀ {P : AbFunctor (HodgeTest k) → Prop}, IsClosedClass P →
      (∀ c : HodgeTest k, P (freeAb (reprBy c))) → P N)
    (c : HodgeTest k) :
    Bijective (lerayHirsch (Φ := abTensor N)
      (fun i : Σ a : ℕ, ofVectorSpaceIndex k (H N hodgeCoeff a) ↦
        H.push _ exteriorAlg.mulPairing i.fst
          ((i.snd : H N hodgeCoeff i.fst).mapExactFunctor (abTensor.flip _)))
      (freeAb (reprBy c))) := by
  classical
  -- By dévissage in the first factor, the products with a basis `b` of the forms on `c` give a
  -- bijection. Both maps are the cross product on `H(N) ⊗ forms(c)`: the coordinates for the
  -- basis of `H(N)` are exchanged for those for `b`.
  obtain ⟨J, b, hb⟩ := exists_basis_forms_lerayHirsch c
  let I := Σ a, ofVectorSpaceIndex k (H N hodgeCoeff a)
  let forms : (I × J →₀ k) ≃+ (I →₀ TotalH (freeAb (reprBy c)) hodgeCoeff) :=
    curryAddEquiv (α := I).trans (mapRange.addEquiv
      (b.repr.symm.toAddEquiv.trans (.trans (.symm .ulift) (sectionEquiv hodgeCoeff c))))
  let classes : (I × J →₀ k) ≃ₗ[k] (J →₀ Π₀ a, H N hodgeCoeff a) :=
    Finsupp.domLCongr (.prodComm _ J) ≪≫ₗ curryLinearEquiv k ≪≫ₗ
      mapRange.linearEquiv (DFinsupp.basis fun a ↦ ofVectorSpace k (H N hodgeCoeff a)).repr.symm
  refine (bijective_iff_of_comm_sq ?_ forms.bijective
      (h_devissage isClosedClass_isLerayHirschBasis hb)).1 classes.bijective
  -- Both sides are additive: compare them on `r • x ⊗ b j`.
  refine fun w ↦ w.induction_linear (by simp [map_zero])
    (fun u v hu hv ↦ by simp only [map_add, hu, hv]) fun ⟨⟨a, x⟩, j⟩ r ↦ ?_
  have h_forms : forms (single (⟨a, x⟩, j) r) =
      single ⟨a, x⟩ (sectionEquiv hodgeCoeff c ⟨r • b j⟩) := by
    simp [I, forms]
    rfl
  have h_classes : classes (single (⟨a, x⟩, j) r) = single j (r • x.val.toTotalH) := by
    simp [I, classes, DFinsupp.basis]
    rfl
  -- The scalar `r` acts on the coefficients by `ρ`; move it out of the class of `r • b j` ...
  let ρ : hodgeCoeff (k := k) ⟶ hodgeCoeff := (CoeffAction.act r).asHom
  have h_scalar :
      (homReprEquiv c hodgeCoeff).symm (ρ.app c ⟨b j⟩) =
        (homReprEquiv c hodgeCoeff).symm ⟨b j⟩ ≫ ρ := by
    apply (mk₀_bijective ..).injective
    rw [← mk₀_comp_mk₀]
    exact (push_homReprEquiv_symm ρ c ⟨b j⟩).symm
  -- ... and across the product of forms, which is bilinear.
  have h_balanced :
      (abTensor hodgeCoeff).map ρ ≫ exteriorAlg.mulPairing =
        (abTensor.flip hodgeCoeff).map ρ ≫ exteriorAlg.mulPairing := by
    have h_bilinear (A : HodgeTest k) (u v : exteriorAlg.obj A) : u * r • v = r • u * v := by
      rw [mul_smul_comm, smul_mul_assoc]
    exact abTensor_hom_ext fun A u v ↦ congrArg ULift.up (h_bilinear A u.down v.down)
  rw [h_forms, h_classes, lerayHirsch_single, lerayHirsch_single, TotalH.smul_eq_comp]
  exact cross_comp_eq_comp_cross exteriorAlg.mulPairing ρ h_balanced h_scalar x.val

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.NoetherNormalization
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
namespace GRHReadable.New.Variety.CutsOutLocus end GRHReadable.New.Variety.CutsOutLocus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Projective Noether normalisation and homogeneous coordinates of embedded points

Let k be a field. For a tuple `g : ι → L`, `New.Variety.CutsOutLocus.IsHomogeneousSolution k g w`
says that every homogeneous polynomial over k that vanishes at g also vanishes at w. The file proves
projective Noether normalisation by linear forms in characteristic zero and constructs its Galois
closure.

## Main definitions and results

* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the linear forms `Λ₀, …, Λ_d` are a Noether
  normalisation of the cone, that is, their values at `g` are independent and the cone is integral
  over them.
* `New.Variety.CutsOutLocus.exists_isNoetherNormalization`: such forms exist for a non-zero finite
  tuple `g` over a field `k` of characteristic zero.
* `New.Variety.CutsOutLocus.IsNoetherNormalization.GaloisClosure`,
  `New.Variety.CutsOutLocus.IsNoetherNormalization.nonempty_galoisClosure`: the Galois closure of
  the normalisation, a finite algebra `B` over `k[X₀, …, X_d]` with points `b σ` of the cone,
  indexed by a finite group.
* `New.Variety.IsCoordsWithUnit.exists_universal_chart`,
  `New.Variety.IsCoordsWithUnit.exists_mem_open_of_isUnit`: a point ξ over a field F with
  coordinates g spreads out and specialises to the vectors w with w i (resp. aeval w b) a unit that
  satisfy the homogeneous relations of g.
* `New.Variety.IsCoordsWithUnit.exists_app_eq_algebraMap_of_isHomogeneousSolution`: over an
  algebraically closed k, a global function takes one constant value on all such specialisations.

Notions from other files:
* `New.LineBundle.IsHomogeneousCoords`: v is a vector of homogeneous coordinates of the point t for
  L: t lands in U_j exactly when v_j is a unit, and then g_jk(t) = v_k/v_j.
* `New.Variety.IsOpenSubfunctor`: V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A
  such that, for φ: A → B, φ(x) ∈ V(B) iff φ(I)B = B.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

/-!
## Noether normalisation of a cone by linear forms

Noether normalisation is stated for coordinate vectors instead of varieties. A tuple `g : ι → L`
stands for the cone cut out by the homogeneous polynomials over `k` that vanish at `g`.
-/

section NoetherNormalization

open _root_.Fin _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Function _root_.GRHReadable.Finite _root_.Finite _root_.IsScalarTower _root_.FaithfulSMul _root_.Algebra _root_.IsScalarTower.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.RingHom _root_.Algebra.RingHom

namespace New.Variety.CutsOutLocus

variable {k L ι A B C : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
  {u : A} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  {g : ι → B} {v : ι → A} {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
  {F : MvPolynomial ι k} (φ : A →ₐ[k] C) (ψ : A →ₐ[k] L)

/-! ### The cone of a coordinate vector -/

/-! ### Noether normalisation -/

variable {Λ} {g : ι → L}

/-- Noether normalisation. Let `g` be a non-zero tuple, indexed by a finite type `ι`, in a field `L`
over a field `k` of characteristic zero. Then there are linear forms `Λ₀, …, Λ_d` over `k` with
`Λ₀(g) ≠ 0` that form a Noether normalisation of `u • g` for every unit `u` of `L`. This means the
values `Λ_j(u • g)` satisfy no non-zero homogeneous polynomial relation over `k`, and every
field-valued point `v` on the cone of `u • g` is integral over any image of a `k`-algebra that
contains the values `Λ_j(v)`. -/
lemma exists_isNoetherNormalization [CharZero k] [Finite ι] (hg : g ≠ 0) :
    ∃ (d : ℕ) (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1),
      evalForms Λ g 0 ≠ 0 ∧ ∀ u : Lˣ, IsNoetherNormalization (k := k) (d := d) Λ (u • g) := by
  -- Start from the coordinates, linear forms without a non-trivial common zero on the cone of
  -- `g`. While the values at `g` satisfy a homogeneous relation, one form can be dropped; once
  -- they satisfy none, the forms are a Noether normalisation.
  obtain ⟨n, Λ, h_base⟩ :
      ∃ (n : ℕ) (Λ : Fin n → homogeneousSubmodule ι k 1),
        ∀ {K : Type} [Field K] [Algebra k K] (v : ι → K), IsHomogeneousSolution k g v →
          (∀ j : Fin n, (Λ j).val.aeval v = (0 : K)) → v = 0 := by
    refine ⟨Nat.card ι, fun j ↦ ⟨X ((equivFin ι).symm j), isHomogeneous_X k _⟩,
      fun v _ h_zero ↦ funext fun i ↦ ?_⟩
    simpa using h_zero (equivFin ι i)
  induction n with
  | zero => cases hg (h_base g .refl nofun)
  | succ n ih =>
    by_cases h_ind : IsHomogeneousSolution k (evalForms Λ g) (X (R := k))
    · -- no relation: in particular `X 0` is none, so `Λ 0` does not vanish at `g`
      have h_ne : evalForms Λ g 0 ≠ 0 := by simpa using h_ind (isHomogeneous_X k 0)
      refine ⟨n, Λ, h_ne, fun u ↦ ⟨fun m F hF h_rel ↦ h_ind hF ?_, fun φ p v hv ↦ ?_⟩⟩
      · -- no relation at `u • g` either: it would be one at `g`, up to a power of `u`
        simpa [u.smul_def, aeval_smul_of_isHomogeneous hF] using h_rel
      · -- a point of the cone of `u • g` lies on the cone of `g`
        have hv_g : IsHomogeneousSolution k g v := by grind [IsHomogeneousSolution, Units.smul_def]
        exact isIntegralElem_of_no_common_zero h_base φ p v hv_g
    · obtain ⟨m, f, hf, h_rel, hf₀⟩ : ∃ (m : ℕ) (f : MvPolynomial (Fin (n + 1)) k),
          f.IsHomogeneous m ∧ aeval (evalForms Λ g) f = 0 ∧ f ≠ 0 := by
        simpa [IsHomogeneousSolution] using h_ind
      -- `k` is infinite, so the non-zero polynomial `f * X 0` has a non-zero value
      obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1) → k, MvPolynomial.eval a (f * X 0) ≠ 0 := by
        by_contra! h_all
        exact mul_ne_zero hf₀ (X_ne_zero 0) (MvPolynomial.funext fun a ↦ by simpa using h_all a)
      obtain ⟨hfa, ha₀⟩ : MvPolynomial.eval a f ≠ 0 ∧ a 0 ≠ 0 := by simpa [not_or] using ha
      -- eliminate `Λ 0`: the `n` new forms still have no non-trivial common zero on the cone
      exact ih (fun j ↦ Λ j.succ - (a j.succ / a 0) • Λ 0) fun x hx h_zero ↦
        h_base x hx (aeval_eq_zero_of_eliminated_forms hf h_rel hfa ha₀ hx h_zero)

/-- Let `t` be transcendental over `L`, `j : B → Ω` a map of `k`-algebras with zero kernel, and `b`
a tuple over `B` with `j ∘ b = t • w` for a tuple `w` of elements of `Ω` integral over `L`. Every
polynomial relation of `b` holds for `u • φ ∘ b`, for every map `φ` of `k`-algebras from `B` to a
field `K` and every `u`: the relation splits into homogeneous relations of `w`, which `b`
satisfies. -/
lemma ker_aeval_le_ker_aeval_smul_of_transcendental {κ B K Ω : Type} [CommRing B]
    [Algebra k B] [Field K] [Algebra k K] [Field Ω] [Algebra L Ω] [Algebra k Ω]
    [IsScalarTower k L Ω] {t : Ω} (ht : Transcendental L t) (j : B →ₐ[k] Ω)
    (hj_ker : ∀ r : B, j r = 0 → r = 0) (b : κ → B) (w : κ → integralClosure L Ω)
    (hw : t • toAlgHom k (integralClosure L Ω) Ω ∘ w = j ∘ b) (φ : B →ₐ[k] K) (u : K) :
    ker (aeval (R := k) b) ≤ ker (aeval (R := k) (u • φ ∘ b)) := by
  have h_tw : IsHomogeneousSolution k w (t • toAlgHom k (integralClosure L Ω) Ω ∘ w) :=
    .smul _ t .refl
  rw [hw] at h_tw
  have hwb : IsHomogeneousSolution k w b :=
    .of_ker j (AlgHom.id k B) (fun r hr ↦ by rw [hj_ker r hr, map_zero]) h_tw
  refine fun F hF ↦ (hwb.smul φ u).aeval_eq_zero_of_transcendental ht.integralClosure ?_
  show aeval (t • toAlgHom k (integralClosure L Ω) Ω ∘ w) F = 0
  rw [hw]
  exact (comp_aeval_apply b j F).symm.trans (by rw [RingHom.mem_ker.mp hF, map_zero])

/-- Let `t` be transcendental over `L`, `j : B → Ω` a map of `k`-algebras with zero kernel, and each
tuple `t⁻¹ • j ∘ b σ` integral over `L`. Let `B` be finite over `k[X₀, …, X_d]` by `f`, with
`Λ` taking `b σ₀` to `f ∘ X`. Then for every map `φ` from `B` to an algebraically closed field
and every `u`, some map `χ` from `B` has `χ ∘ b σ = u • φ ∘ b σ` for all `σ`. -/
lemma exists_algHom_comp_eq_smul {G B K Ω : Type} [CommRing B] [Algebra k B] [Field K]
    [IsAlgClosed K] [Algebra k K] [Field Ω] [Algebra L Ω] [Algebra k Ω] [IsScalarTower k L Ω]
    {t : Ω} (ht : Transcendental L t) (ht_ne : t ≠ 0) (j : B →ₐ[k] Ω)
    (hj_ker : ∀ r : B, j r = 0 → r = 0) (b : G → ι → B)
    (hw_int : ∀ (σ : G) (i : ι), IsIntegral L ((t⁻¹ • j ∘ b σ) i))
    (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B) (hf_fin : f.toRingHom.Finite) (σ₀ : G)
    (hΛb : evalForms Λ (b σ₀) = f ∘ X) (φ : B →ₐ[k] K) (u : K) :
    ∃ χ : B →ₐ[k] K, ∀ σ : G, χ ∘ b σ = u • φ ∘ b σ := by
  -- `j ∘ b = t • w` with `w` integral over `L`, so every relation of `b` holds for `u • φ ∘ b`;
  -- as `B` is integral over the polynomials `Λ` in the `b σ₀ i`, `χ` extends `u • φ ∘ b`.
  let w : G × ι → integralClosure L Ω := fun (σ, i) ↦ ⟨_, hw_int σ i⟩
  have hw : t • toAlgHom k (integralClosure L Ω) Ω ∘ w = j ∘ ↿b := by
    funext ⟨σ, i⟩
    exact mul_inv_cancel_left₀ ht_ne _
  have hker : ker (aeval (R := k) ↿b) ≤ ker (aeval (R := k) (u • φ ∘ ↿b)) :=
    ker_aeval_le_ker_aeval_smul_of_transcendental ht j hj_ker ↿b w hw φ u
  obtain ⟨χ, hχ⟩ : ∃ χ : B →ₐ[k] K, χ.comp (aeval ↿b) = aeval (u • φ ∘ ↿b) :=
    exists_algHom_comp_eq_of_integral _ _ (isIntegral_aeval_of_evalForms_eq f hf_fin b σ₀ hΛb) hker
  refine ⟨χ, fun σ ↦ funext fun i ↦ ?_⟩
  simpa [Function.HasUncurry.uncurry] using DFunLike.congr_fun hχ (X (σ, i))

variable [CharZero k] [Finite ι]

/-- A Noether normalisation `Λ` of a finite tuple `g` with entries in a field `L`, over a field `k`
of characteristic zero, has a Galois closure
(`New.Variety.CutsOutLocus.IsNoetherNormalization.GaloisClosure`). -/
lemma IsNoetherNormalization.nonempty_galoisClosure (hΛ : IsNoetherNormalization Λ g) :
    Nonempty (IsNoetherNormalization.GaloisClosure Λ g) := by
  -- Take `t` transcendental over `L`. The values of `Λ` at `t • g` are algebraically independent,
  -- so they embed `A = k[X]` in an algebraically closed field `Ω`, and `t • g` is integral over
  -- `A`. `B` is a Galois hull of `t • g` over `A` and the `b σ` are the conjugates of `t • g`.
  obtain ⟨h_no_rel, h_integral⟩ := hΛ
  let Ω : Type := AlgebraicClosure (RatFunc L)
  let inc : L →ₐ[k] Ω := toAlgHom k L Ω
  let A : Type := MvPolynomial (Fin (d + 1)) k
  obtain ⟨t, ht⟩ : ∃ t : Ω, Transcendental L t :=
    ⟨_, (transcendental_algebraMap_iff (algebraMap_injective _ Ω)).mpr RatFunc.transcendental_X⟩
  have ht_ne : t ≠ 0 := by simpa using not_exists.mp ht .X
  have h_tg : IsHomogeneousSolution k g (t • inc ∘ g) := .smul inc t .refl
  algebraize [(aeval (R := k) (evalForms Λ (t • inc ∘ g))).toRingHom]
  -- The values of `Λ` at `t • g` are `t` times those at `g`, which satisfy no nonzero homogeneous
  -- relation. (`using!`: the algebra instance comes from `algebraize`.)
  have h_faithful : FaithfulSMul A Ω := by
    refine (faithfulSMul_iff_algebraMap_injective A Ω).mpr
      (algebraicIndependent_iff.mpr fun F ↦ ?_)
    simpa using! h_no_rel.aeval_eq_zero_of_transcendental ht
  have h_forms_X : evalForms Λ (t • inc ∘ g) = aeval (R := k) (evalForms Λ (t • inc ∘ g)) ∘ X :=
    funext fun l ↦ (aeval_X _ l).symm
  have h_int (i : ι) : IsIntegral A ((t • inc ∘ g) i) := h_integral (aeval _) X _ h_tg h_forms_X i
  -- `incA : B → Ω` is an injective `A`-algebra map with `incA ∘ x = t • inc ∘ g`
  obtain ⟨B, fintypeGal, incA, x, hinv, hfin, h_incA_inj, h_incA_x⟩ := exists_galois_hull h_int
  algebraize [(algebraMap A B).comp C]
  let j : B →ₐ[k] Ω := incA.restrictScalars k
  let f : A →ₐ[k] B := toAlgHom k A B
  have hjf : j ∘ f ∘ X = evalForms Λ (t • inc ∘ g) :=
    funext fun i ↦ (incA.commutes _).trans (aeval_X _ i)
  let b (σ : Gal(B/A)) : ι → B := σ.toAlgHom.restrictScalars k ∘ x
  -- `h_incA_x` with `j`, the form that the rewrites below need
  have h_jx : j ∘ x = t • inc ∘ g := h_incA_x
  have hj_ker : ∀ r : B, j r = 0 → r = 0 := fun r hr ↦ h_incA_inj (hr.trans (map_zero incA).symm)
  have hb (σ : Gal(B/A)) : IsHomogeneousSolution k g (b σ) :=
    .of_ker j _ (fun r hr ↦ by rw [hj_ker r hr, map_zero]) (by rwa [h_jx])
  have hx_forms : evalForms Λ x = f ∘ X := by
    apply h_incA_inj.comp_left
    calc incA ∘ evalForms Λ x = evalForms Λ (j ∘ x) := (evalForms_map Λ j x).symm
      _ = incA ∘ f ∘ X := by rw [h_jx]; exact hjf.symm
  -- `σ` fixes the image of `A`
  have hΛb (σ : Gal(B/A)) : evalForms Λ (b σ) = f ∘ X := by
    rw [evalForms_map, hx_forms]
    exact funext fun i ↦ σ.commutes (X i)
  have hf_inj : Injective f := .of_comp (f := incA) fun a a' h ↦
    algebraMap_injective A Ω <| by simpa [f] using h
  refine ⟨{
    G := .of Gal(B/A), B := .of k B, fintype := inferInstance, f := f, b := b,
    isHomogeneousSolution := hb, evalForms_eq := hΛb, finite := hfin, injective := hf_inj,
    exists_shift := fun {K _ _ _} φ ψ u hu ↦ ?_ }⟩
  -- Dividing by `t`: `t⁻¹ • j ∘ b σ` is integral over `L`, since `Λ` has values in `L` there.
  have hw_int (σ : Gal(B/A)) (i : ι) : IsIntegral L ((t⁻¹ • j ∘ b σ) i) := by
    refine h_integral inc (evalForms Λ g) _ ((hb σ).smul j t⁻¹) ?_ i
    simp [hΛb, hjf, ht_ne]
  -- So scaling `φ ∘ b` by `u` is induced by a map `χ` on `B`; it agrees with `ψ` on `A`.
  obtain ⟨χ, hχb⟩ : ∃ χ : B →ₐ[k] K, ∀ σ : Gal(B/A), χ ∘ b σ = u • φ ∘ b σ :=
    exists_algHom_comp_eq_smul ht ht_ne j hj_ker b hw_int f hfin 1 (hΛb 1) φ u
  have hχf : χ ∘ f ∘ X = u • φ ∘ f ∘ X := by
    simpa [hΛb] using congrArg (evalForms Λ) (hχb 1)
  have h_agree : χ.comp f = ψ.comp f := algHom_ext (congrFun (hχf.trans hu))
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(B/A), ∀ a : B, ψ a = χ (τ a) := exists_algEquiv_of_comp_eq hinv h_agree
  refine ⟨τ, fun σ ↦ ?_⟩
  rw [← hχb (τ * σ)]
  exact funext fun i ↦ hτ (b σ i)

/-- The Galois closure of a Noether normalisation `Λ` of a finite tuple `g` with entries in a field
`L`, over a field `k` of characteristic zero. There are a finite group `G`, a map of `k`-algebras
`f : k[X₀, …, X_d] → B` and tuples `b σ` over `B`, `σ ∈ G`, such that: (a) each `b σ` lies on the
cone of `g`, and `Λ j` takes the value `f (X j)` at it; (b) `f` is finite and injective; (c) if `φ`,
`ψ` map `B` to an algebraically closed field and `ψ (f (X j)) = u φ (f (X j))` for all `j`, then for
some `τ ∈ G` we have `ψ (b σ) = u φ (b (τ σ))` for all `σ`. -/
lemma IsNoetherNormalization.exists_galois_closure (hΛ : IsNoetherNormalization Λ g) :
    ∃ (G : GrpCat.{0}) (B : CommAlgCat k) (_ : Fintype G)
        (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B)
        (b : G → ι → B),
      -- (a)
      (∀ σ : G, IsHomogeneousSolution k g (b σ) ∧ evalForms Λ (b σ) = f ∘ X) ∧
      -- (b)
      f.toRingHom.Finite ∧ Injective f ∧
      -- (c)
      ∀ {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K),
        u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ : G, ∀ σ : G, ψ ∘ b σ = u • φ ∘ b (τ * σ) := by
  obtain ⟨⟨G, B, fintypeG, f, b, hb_hom, hb_lv, h_fin, h_inj, h_conj⟩⟩ :=
    hΛ.nonempty_galoisClosure
  exact ⟨G, B, fintypeG, f, b, fun σ ↦ ⟨hb_hom σ, hb_lv σ⟩, h_fin, h_inj, h_conj⟩

end New.Variety.CutsOutLocus

end NoetherNormalization

/-!
## Homogeneous coordinates of points of an embedded variety

Points of a scheme Y over Spec R with values in k-algebras A (`New.Variety.PointsIn`) are described
by homogeneous coordinates for a line bundle L that embeds Y (`New.LineBundle.IsProjEmbedding`,
finite index set ι).
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.AlgebraicGeometry _root_.MvPolynomial _root_.GRHReadable.New.Variety.CutsOutLocus _root_.CommAlgCat _root_.GRHReadable.New.ProjSpace _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.CategoryTheory.Over _root_.CategoryTheory.Category

variable {k ι : Type} {F : Type} [Field k]
  {R : CommRingCat} [Algebra R.carrier k] {Y : Over (Spec R)}
  (L : LineBundle Y.left ι) {A B : CommAlg k} (x x' : PointsIn Y A)
  (v : ι → A) [Field F] [Algebra k F] [hL : Fact (L.IsProjEmbedding Y.hom)]

/-- If étale charts of dimension d cover Y (`IsChartCovered`), a point x over a field comes, along
some κ, from the universal point of such a chart that has coordinates with a unit entry. -/
lemma IsCoordsWithUnit.exists_chart_coords (hK : IsField A) {d : ℕ}
    [IsChartCovered d (algPointsOf k R Y)] :
    ∃ (c : EtaleChart d (algPointsOf k R Y)) (κ : c.coordRing ⟶ A) (w : ι → c.coordRing),
      PointsIn.map κ c.point = x ∧ IsCoordsWithUnit L c.point w := by
  -- `x` lands in some `L.opens i`. Shrink a chart around `x` into that open set; there the
  -- functions `L.transition i j` are homogeneous coordinates whose `i`-th entry is a unit.
  let fieldA : Field A := hK.toField
  obtain ⟨i, hi⟩ : ∃ i : ι, LandsIn x.down.left (L.opens i) := L.exists_landsIn x.down.left
  -- The points that land in `L.opens i` form an open subfunctor `U`, which contains `x`.
  let U : Subfunctor (algPointsOf k R Y) :=
    ⟨fun _ ↦ {y | LandsIn y.down.left (L.opens i)}, by tauto⟩
  -- Along `ψ : A ⟶ B` the point `PointsIn.map ψ y` is `Spec ψ` followed by `y`.
  have h_map_left : ∀ (A B : CommAlg k) (ψ : A ⟶ B) (y : PointsIn Y A),
      (PointsIn.map ψ y).down.left = specMap ψ.hom ≫ y.down.left := by tauto
  have hU : IsOpenSubfunctor U :=
    isOpenSubfunctor_of_landsIn (fun y ↦ y.down.left) h_map_left U fun _ _ ↦ .rfl
  obtain ⟨c, ⟨κ, hκ⟩, hc⟩ := hU.exists_mem_locus_and_point_mem hK hi
  have h_coords : L.IsHomogeneousCoords c.point.down.left
      (fun j : ι ↦ L.transition i j _ c.point.down.left) :=
    hL.out.isLinearSystem.isHomogeneousCoords_transition hc
  exact ⟨c, _, fun j ↦ L.transition i j _ c.point.down.left, hκ, h_coords, i,
    L.isUnit_transition hc hc⟩

variable {L x x' v} {ξ : PointsIn Y (of k F)} {g : ι → of k F} {i : ι}

omit [Fact (L.IsProjEmbedding Y.hom)] in
/-- Two vectors of coordinates with a unit entry of the same point `x` differ by a unit of `A`. -/
lemma IsCoordsWithUnit.exists_unit_smul_eq {w : ι → A} (hv : IsCoordsWithUnit L x v)
    (hw : IsCoordsWithUnit L x w) :
    ∃ u : Aˣ, u • v = w := by
  -- The unit is `w i / v i`, for a coordinate `v i` that is a unit; `w i` is a unit too, as `x`
  -- lands in `L.opens i`.
  obtain ⟨hv_coords, i, hvi⟩ := hv
  obtain ⟨hv_lands_iff, hv_transition⟩ := hv_coords i
  obtain ⟨hw_lands_iff, hw_transition⟩ := hw.left i
  have hwi : IsUnit (w i) := hw_lands_iff.mp (hv_lands_iff.mpr hvi)
  refine ⟨(hvi.ringInverse.mul hwi).unit, funext fun j ↦ ?_⟩
  -- Both `v j / v i` and `w j / w i` are the value of the chart function `L.transition i j` at `x`.
  have h_chart : v j * Ring.inverse (v i) = w j * Ring.inverse (w i) :=
    (hv_transition j hvi).symm.trans (hw_transition j hwi)
  calc Ring.inverse (v i) * w i * v j = v j * Ring.inverse (v i) * w i := by ring
    _ = w j := by rw [h_chart, Ring.inverse_mul_cancel_right _ _ hwi]

/-- If `v` is a vector of coordinates with a unit entry of `x`, `φ : A ⟶ B` is a map of
`k`-algebras and `u` is a unit of `B`, then `u • φ ∘ v` is a vector of coordinates with a unit entry
of the image of `x` under `φ`. -/
lemma IsCoordsWithUnit.map_unit_smul (hv : IsCoordsWithUnit L x v) (φ : A ⟶ B) (u : Bˣ) :
    IsCoordsWithUnit L (x.map φ) (u • φ ∘ v) := by
  obtain ⟨h_lifts, i, hi⟩ := hv
  -- the coordinates map along `φ` and scale by `u`; the entry `i` stays a unit
  have h_coords : L.IsHomogeneousCoords (x.map φ).down.left (u • φ ∘ v) :=
    (h_lifts.map hL.out.isLinearSystem hi _).smul u.isUnit
  exact ⟨h_coords, i, u.isUnit.mul (hi.map φ.hom)⟩

lemma IsCoordsWithUnit.comp (h : IsCoordsWithUnit L x v) (φ : A ⟶ B) :
    IsCoordsWithUnit L (x.map φ) (φ ∘ v) := by
  simpa using h.map_unit_smul φ 1

/-- Two `A`-points of `Y` with the same vector `v` of coordinates with a unit entry are equal. -/
lemma IsCoordsWithUnit.ext (h : IsCoordsWithUnit L x v) (H : IsCoordsWithUnit L x' v) :
    x = x' := by
  -- `L` is an embedding: two points over the base with the same coordinates agree.
  obtain ⟨hx_coords, i, hvi⟩ := h
  obtain ⟨hx'_coords, -⟩ := H
  have h_base : x.down.left ≫ Y.hom = x'.down.left ≫ Y.hom :=
    (Over.w x.down).trans (Over.w x'.down).symm
  have h_lands : LandsIn x.down.left (L.opens i) := ((hx_coords i).left).mpr hvi
  have h_left : x.down.left = x'.down.left :=
    hL.out.eq_of_isHomogeneousCoords h_base hx_coords hx'_coords ⟨i, h_lands⟩
  exact ULift.down_injective (OverMorphism.ext h_left)

/-! ### Points over a field: descent, spreading out and specialisation -/

variable [Finite ι]

/-- Descent. Let ξ be a point over a field F with coordinates g, and φ : A → F injective. If
g = g_i φ(v) for a vector v over A, then ξ comes from a point over A with coordinates v. -/
lemma IsCoordsWithUnit.exists_descend_of_injective (hξ : IsCoordsWithUnit L ξ g) (φ : A ⟶ of k F)
    (φ_inj : Function.Injective φ) (h_coord : g i • φ ∘ v = g) :
    ∃ x : PointsIn Y A, IsCoordsWithUnit L x v ∧ ξ = x.map φ := by
  -- View `Y` as a closed subscheme of projective space. The vector `v` gives a point `t` of
  -- projective space over `A` with image `ξ` under `φ`; as `φ` is injective, `t` lies in `Y`.
  -- Some entry `g l = g i * φ (v l)` is a unit, so `g i` is a unit; then `g i * φ (v i) = g i`
  -- gives `v i = 1`.
  obtain ⟨l, hgl_unit⟩ : ∃ l : ι, IsUnit (g l) := hξ.right
  have hgi_unit : IsUnit (g i) := by
    rw [← congrFun h_coord l] at hgl_unit
    exact isUnit_of_mul_isUnit_left hgl_unit
  have hvi : v i = 1 :=
    (map_eq_one_iff _ φ_inj).mp (hgi_unit.mul_eq_left.mp (congrFun h_coord i))
  have hv : IsUnit (v i) := by simp [hvi]
  obtain ⟨j, _, hj, rfl⟩ := hL.out.exists_isClosedImmersion
  obtain ⟨t, ht_over, ht⟩ := exists_isHomogeneousCoords (Opposite.unop ((specAlg k R).obj A)).hom hv
  -- `ξ` and the image of `t` both have coordinates `g` and lie over the same point of `Spec R`.
  -- (The two sides lie over `Spec R` only after unfolding the structure maps, hence `erw`.)
  have h_image : ξ.down.left ≫ j = Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ t := by
    have h_coords_image : LineBundle.IsHomogeneousCoords ((hyperplaneBundle ι).pull Limits.prod.fst)
        (Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ t) g :=
      h_coord ▸ (ht.map (isLinearSystem_hyperplaneBundle.pull _) hv _).smul hgi_unit
    refine isProjEmbedding_projSpace.eq_of_isHomogeneousCoords ?_ hξ.left h_coords_image
      (LineBundle.exists_landsIn _ _)
    erw [assoc, hj, assoc, ht_over, w, w ((specAlg ..).map φ).1]
  -- The ideal `J` cutting out the locus where `t` lies in `Y` is killed by `φ`, hence is zero.
  obtain ⟨J, -, hJ⟩ := exists_ideal_le_ker_iff_factors j t
  have h_ker_le : RingHom.ker φ.hom.toRingHom ≤ RingHom.ker (RingHom.id A) :=
    ((RingHom.injective_iff_ker_eq_bot _).mp φ_inj).le.trans bot_le
  have hJ0 : J ≤ RingHom.ker (RingHom.id A) :=
    ((hJ φ.hom.toRingHom).mpr ⟨ξ.down.left, h_image⟩).trans h_ker_le
  obtain ⟨x, rfl⟩ : ∃ x : Spec (CommRingCat.of A) ⟶ Y.left, x ≫ j = t := by
    simpa using (hJ (RingHom.id A)).mp hJ0
  -- `x` lies over `Spec R`, since `x ≫ j` does
  have h_x_over : x ≫ Y.hom = (Opposite.unop ((specAlg k R).obj A)).hom := by
    rw [← hj, ← Category.assoc]
    exact ht_over
  let y : PointsIn Y A := ⟨homMk x h_x_over⟩
  have hx : IsCoordsWithUnit (((hyperplaneBundle ι).pull Limits.prod.fst).pull j) y v :=
    ⟨ht, i, hv⟩
  -- The image of `y` under `φ` has coordinates `g i • φ ∘ v = g`, as `ξ` has.
  have hx_map : IsCoordsWithUnit (((hyperplaneBundle ι).pull Limits.prod.fst).pull j)
      (PointsIn.map φ y) g := by
    simpa [← Units.smul_def, h_coord] using hx.map_unit_smul φ hgi_unit.unit
  exact ⟨_, hx, hξ.ext hx_map⟩

/-- Spreading out. Let ξ be a point over a field F with coordinates g, and let v_i ≠ 0 for some v
satisfying the homogeneous relations of g. Then there are a k-algebra D, a point y over D, a map j :
D → F and polynomials G_d (d ∈ D) with two properties. (a) j is injective and ξ = j(y). (b) Let w
over a k-algebra C satisfy the homogeneous relations of g, with w_i a unit. Then some φ : D → C has
φ(d) associated to G_d(w) for all d, and φ(y) has coordinates w. -/
lemma IsCoordsWithUnit.exists_universal_chart (hξ : IsCoordsWithUnit L ξ g)
    (hv : CutsOutLocus.IsHomogeneousSolution k g v) (hvi : v i ≠ 0) :
    ∃ (D : CommAlgCat k) (y : PointsIn Y D), ∃ (j : D ⟶ of k F) (G : D → MvPolynomial ι k),
      -- (a)
      (Function.Injective j ∧ ξ = PointsIn.map j y) ∧
      -- (b)
      ∀ {C : CommAlgCat k} {w : ι → C},
        CutsOutLocus.IsHomogeneousSolution k g w →
        IsUnit (w i) →
        ∃ φ : D ⟶ C,
          (∀ d : D, Associated (aeval w (G d)) (φ d)) ∧ IsCoordsWithUnit L (y.map φ) w := by
  -- `D` is the coordinate ring of the affine chart `X i = 1`: polynomials modulo those vanishing at
  -- `(g i)⁻¹ • g`. Homogeneous relations of `g` hold for `w`, so evaluation at `(w i)⁻¹ • w`
  -- factors through `D`.
  have hgi : IsUnit (g i) := by simpa [hvi] using hv (isHomogeneous_X _ i)
  -- `homog P` is homogeneous (`h_homog_deg`) and agrees with `P` under algebra maps with `X i ↦ 1`
  -- (`h_chart`).
  have h_homog (P : MvPolynomial ι k) : ∃ G : MvPolynomial ι k, G.IsHomogeneous P.totalDegree ∧
      ∀ {A : Type} [CommRing A] [Algebra k A] (φ : MvPolynomial ι k →ₐ[k] A),
        φ (X i) = 1 → φ G = φ P :=
    exists_homogenization (isHomogeneous_X k i) P le_rfl
  choose homog h_homog_deg h_chart using h_homog
  -- Evaluation at `(w i)⁻¹ • w` agrees up to a unit with evaluating the homogenisation at `w`.
  have h_eval {C : CommAlg k} {w : ι → C} (u : IsUnit (w i)) :
      ∃ φ : MvPolynomial ι k →ₐ[k] C,
        w i • φ ∘ X = w ∧ ∀ P, Associated ((homog P).aeval w) (φ P) := by
    refine ⟨aeval (u.unit⁻¹.1 • w), by simp [← mul_assoc, funext_iff], fun P ↦ ?_⟩
    simp [← h_chart P, aeval_smul_of_isHomogeneous (h_homog_deg _), associated_unit_mul_right,
      IsUnit.pow]
  -- (`@` keeps `C` and `w` implicit in the chosen functions)
  choose φ hφX hφG using @h_eval
  -- `D = k[X] / ker (φ hgi)` embeds in `F`, so `ξ` descends to `y` with coordinates `X` mod kernel.
  obtain ⟨y, hy, hξy⟩ :=
    hξ.exists_descend_of_injective (ofHom _) (kerLiftAlg_injective (φ hgi)) (v := fun l ↦ ⟦X l⟧)
      (hφX hgi)
  refine ⟨.of k (MvPolynomial ι k ⧸ RingHom.ker (φ hgi)), y, ofHom (kerLiftAlg (φ hgi)),
    fun d ↦ homog d.out, ⟨kerLiftAlg_injective _, hξy⟩, fun hw u ↦ ?_⟩
  have h_ker (P : MvPolynomial ι k) (hP : P ∈ RingHom.ker (φ hgi)) : φ u P = 0 :=
    (hφG u P).eq_zero_iff.mp (hw (h_homog_deg P) ((hφG hgi P).eq_zero_iff.mpr hP))
  refine ⟨ofHom (Quotient.liftₐ _ (φ u) h_ker), fun d ↦ ?_, ?_⟩
  · conv_rhs => rw [← Quotient.out_eq d]
    exact hφG u d.out
  · -- The image of `y` has coordinates `w i • φ u ∘ X = w`. (`rw` cannot replace `w` here, as
    -- `φ u` depends on it.)
    exact (hφX u).subst (hy.map_unit_smul _ u.unit)

/-- Let `Y` be a scheme over `Spec R` with a line bundle `L` embedding it in projective space, and
let `k` be an algebraically closed `R`-algebra. Let `ξ` be an `F`-point of `Y` over a field `F ⊇ k`
with `L`-coordinates `g`, one of them a unit, and let `f` be a map from the functor `A ↦ Y(A)` on
`k`-algebras to the affine line. Then there is `c ∈ k` such that `f(x) = c` for every point
`x ∈ Y(A)` over a nonzero `k`-algebra `A` whose `L`-coordinates `v` have a unit entry and lie on the
cone of `g`, i.e. every homogeneous polynomial over `k` vanishing at `g` vanishes at `v`. -/
lemma IsCoordsWithUnit.exists_app_eq_algebraMap_of_isHomogeneousSolution
    (hξ : IsCoordsWithUnit L ξ g) [IsAlgClosed k] (f : algPointsOf k R Y ⟶ affineSpace k 1) :
    ∃ c : k, ∀ {A : CommAlg k} [Nontrivial A] {x : PointsIn Y A} {v : ι → A},
      IsCoordsWithUnit L x v →
      CutsOutLocus.IsHomogeneousSolution k g v → (f A x).down 0 = algebraMap k A c := by
  have h_nonempty : Nonempty ι := hξ.right.nonempty
  have h_f_map {A B : CommAlg k} (φ : A ⟶ B) (y : PointsIn Y A) :
      (f.app B (PointsIn.map φ y)).down 0 = φ ((f.app A y).down 0) :=
    congrArg (fun a ↦ a.down 0) (f.naturality_apply φ y)
  -- The value at `ξ` lies in every valuation ring `V` over `k`: dividing by the coordinate of
  -- largest valuation shows that `ξ` comes from a point over `V`. So it is integral over `k`.
  have h_integral : (algebraMap k F).IsIntegralElem ((f.app _ ξ).down 0) := by
    refine isIntegralElem_of_valuationSubring fun V hV ↦ ?_
    have h_max : ∃ i : ι, ∀ l : ι, ∃ x : V, x • g i = g l := Finite.exists_max (V.valuation ∘ g)
    choose i w hw using h_max
    -- the inclusion of `V`, as a subalgebra of `F`
    let toF : of k (⟨V.toSubsemiring, hV⟩ : Subalgebra k F) ⟶ of k F :=
      ofHom (Subalgebra.val ⟨V.toSubsemiring, hV⟩)
    have h_scaled : g i • ⇑toF ∘ w = g := funext fun l ↦ (mul_comm _ _).trans (hw l)
    obtain ⟨y, -, rfl⟩ := hξ.exists_descend_of_injective toF Subtype.val_injective h_scaled
    rw [h_f_map]
    exact Subtype.prop _
  -- As `k` is algebraically closed, this value is a constant `c`.
  obtain ⟨c, hc⟩ : ∃ c, algebraMap k F c = (f.app _ ξ).down 0 :=
    IsAbsIntegrallyClosed.mem_range_of_isIntegralElem h_integral
  refine ⟨c, fun {A} _ {x v} hx hv ↦ ?_⟩
  -- Both `ξ` and `x` are images of one point `y` over `D`, and `j : D ⟶ F` is injective.
  obtain ⟨i, hvi⟩ : ∃ i : ι, IsUnit (v i) := hx.right
  obtain ⟨D, y, j, G, ⟨j_inj, rfl⟩, h_spec⟩ := hξ.exists_universal_chart hv hvi.ne_zero
  obtain ⟨φ, -, hφ⟩ := h_spec hv hvi
  have h_f_y : (f.app D y).down 0 = algebraMap k D c :=
    j_inj ((h_f_map j y).symm.trans <| hc.symm.trans (j.hom.commutes c).symm)
  rw [hx.ext hφ, h_f_map, h_f_y]
  exact φ.hom.commutes c

/-- Let ξ be a point over a field F with coordinates g, lying in an open subfunctor V. Some
polynomial b with b(g) ≠ 0 has the property: every w that satisfies the homogeneous relations
of g and makes b(w) a unit is a vector of coordinates of a point of V. -/
lemma IsCoordsWithUnit.exists_mem_open_of_isUnit (hξ : IsCoordsWithUnit L ξ g)
    {V : Subfunctor (algPointsOf k R Y)} (hV : IsOpenSubfunctor V) (hξV : ξ ∈ V (of k F)) :
    ∃ b : MvPolynomial ι k,
      aeval g b ≠ 0 ∧
      ∀ {C : CommAlg k} {w : ι → C},
        CutsOutLocus.IsHomogeneousSolution k g w →
        IsUnit (aeval w b) →
        ∃ z ∈ V C, IsCoordsWithUnit L z w := by
  -- Spread `ξ` out to a point `z` over a subalgebra `D` of `F`; openness of `V` gives `b ∈ D` whose
  -- invertibility forces the specialisations of `z` into `V`. Take the polynomial `G b * X i`.
  obtain ⟨i, hi⟩ : ∃ i : ι, IsUnit (g i) := hξ.right
  obtain ⟨D, z, -, G, -, h_spec⟩ := hξ.exists_universal_chart .refl hi.ne_zero
  -- `z` specialises to `ξ` itself along `φ₀`, so this specialisation lies in `V`
  obtain ⟨φ₀, hφ₀, h_gen⟩ := h_spec .refl hi
  have h_eq : z.map φ₀ = ξ := h_gen.ext hξ
  have hz : z.map φ₀ ∈ V.obj _ := by rwa [h_eq]
  obtain ⟨b, hb, h_open⟩ := hV.exists_basicOpen φ₀ z (Field.toIsField _) hz
  refine ⟨G b * X i, ?_, fun hw h_unit ↦ ?_⟩
  · have h_Gb : aeval g (G b) ≠ 0 := (hφ₀ b).ne_zero_iff.mpr hb
    simpa using mul_ne_zero h_Gb hi.ne_zero
  · rw [map_mul, aeval_X, IsUnit.mul_iff] at h_unit
    obtain ⟨h_Gb_unit, h_wi_unit⟩ := h_unit
    obtain ⟨φ, hφ, h_coord⟩ := h_spec hw h_wi_unit
    exact ⟨z.map φ, h_open _ φ ((hφ b).isUnit h_Gb_unit), h_coord⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.DimensionFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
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

include hp

/-- Schur's lemma: for Appell–Humbert data (L, B, χ) with positive Riemann form, a linear
endomorphism of the theta functions of type (B, χ) that commutes with the twisted
translations `New.RealComplexForm.thetaShift` by the dual lattice is a scalar. -/
lemma IsAppellHumbert.schur_lemma {Q : End ℂ (B.thetaSpace χ)}
    (h_comm : ∀ a : B.dualLattice, Commute (hB.thetaShiftEnd a) Q) :
    ∃ c : ℂ, Q = c • 1 := by
  -- `Q` commutes with the span of the translations, which is everything, so it is central.
  have central (A : End ℂ (B.thetaSpace χ)) : Commute A Q :=
    Commute.span_left (Set.forall_mem_range.mpr h_comm) A
      (hB.span_range_thetaShiftEnd_eq_top.ge mem_top)
  exact (Algebra.IsCentral.mem_center_iff ℂ).mp (Subring.mem_center_iff.mpr central)

end New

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.TorsionSizes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.ThetaTori.LatticeForm end GRHReadable.New.ThetaTori.LatticeForm
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sizes of theta functions at torsion points: products, bounds and shift bounds

Theta functions (`New.RealComplexForm.thetaSpace`) on a complex torus `V / L`, measured at the
torsion points by a valuation `v` on `ℂ`. The degree is a form `B` (a `LatticeForm L`: it has
complex values B x y, and degrees are added and scaled by reals) with Appell–Humbert data
`New.IsAppellHumbert` and Riemann form `New.RealComplexForm.riemannForm`;
`New.RealComplexForm.thetaShift` is translation with the exponential factor that keeps the degree.
The size `New.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is
`v (exp (-B x x / 2) * f x)`, and `New.ThetaTori.LatticeForm.sizes` is the set of all sizes of
degree `B`, over all multipliers χ of finite order with `New.ThetaTori.IsAmpleType`. Roots of unity
have valuation `1`, so sizes are periodic and do not see these multipliers.

* `New.ThetaTori.mul_shift_mem_sizes`: products of sizes with torsion translates of sizes are sizes.
* `New.ThetaTori.bddAbove_of_mem_sizes`, `New.ThetaTori.IsAmpleType.thetaNorm_pos`: sizes are
  bounded, and the sup norm of `f ≠ 0` is positive.
* `New.ThetaTori.eq_zero_of_torsionPoints`: a holomorphic function that vanishes at all torsion
  points is zero.
* `New.ThetaTori.LatticeForm.HasShiftBound`: the bound `φ ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)`. It passes
  from `B` to `B'` when the Riemann form of `B - B'` is positive
  (`New.ThetaTori.LatticeForm.HasShiftBound.of_isPosRiemann_sub`), and with `C = 1` it compares
  products of translates (`New.ThetaTori.mul_le_iSup_of_hasShiftBound`).

Notions from other files:
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.RealComplexForm.dualLattice`: The dual of L for the Riemann form E of B: the v in V with E(v,
  l) an integer for all l in L.

## Relation to the literature

Known; see `Lib.Shimura.GoodReduction.MultiplicativeNorm` for sources.
-/

noncomputable section

namespace New.ThetaTori

open _root_.Function _root_.Complex _root_.Function.Complex _root_.NNReal _root_.Module _root_.Filter _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.Quotient _root_.Module.Quotient _root_.Submodule.Quotient _root_.Set.Quotient _root_.ZSpan _root_.GRHReadable.New.thetaSpace

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}

/-! ### Definitions -/

variable (v : Valuation ℂ ℝ≥0) (B B' : LatticeForm L)

open _root_.GRHReadable.New.ThetaTori.LatticeForm

variable {v : Valuation ℂ ℝ≥0} {B B' : LatticeForm L} {χ g : V → ℂ}
  {φ ψ : ↥(torsionPoints L) → ℝ≥0} {C : ℝ≥0} {n : ℕ} {f : V → ℂ} {x y w : torsionPoints L}

/-! ### Products, translates and periodicity of sizes -/

variable [IsFullRankLattice L]

/-! ### Finiteness and density of torsion points -/

lemma le_iSup_of_mem_sizes (hφ : φ ∈ B.sizes v) (x : ↥(torsionPoints L)) : φ x ≤ iSup φ :=
  le_ciSup (bddAbove_of_mem_sizes hφ) x

/-- The sup norm `B.thetaNorm v f` of a nonzero theta function `f` of type `(B, χ)` is positive. -/
lemma IsAmpleType.thetaNorm_pos (h_ample : IsAmpleType B χ) (hf : f ∈ B.thetaSpace χ)
    (h_ne : f ≠ 0) : 0 < B.thetaNorm v f := by
  -- `f` is nonzero at some torsion point, and there its size is positive.
  have h_not_zero : ¬∀ x : torsionPoints L, f x = 0 := mt (eq_zero_of_torsionPoints hf.1) h_ne
  simpa [sizeAt, thetaShift, lt_ciSup_iff (bddAbove_of_mem_sizes ⟨h_ample, hf⟩), v.pos_iff]
    using h_not_zero

end New.ThetaTori

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaNormality.NormalGeneration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Orthogonality of theta translates and balls of integral theta functions

Theta functions for a full lattice `L` with Appell–Humbert data with positive Riemann form
(`New.IsPosRiemann`) are acted on by the translations `New.RealComplexForm.thetaShift B a` by the
dual lattice. The file proves an orthogonality relation for these translates. It then studies the
balls of a sup norm ‖f‖ on theta functions, built from the values at torsion points.

## Main definitions and results

* `New.IsAppellHumbert.sum_shift_mul_shift`: the orthogonality relation for the translates of two
  theta functions.
* `New.IsAppellHumbert.exists_proportional_orbit_lattice`: over a valuation ring of `ℂ`, the modules
  generated by the translates of two finite families are proportional. This needs that neither
  family is zero. It also needs a natural number that is a unit of the ring and kills the dual
  lattice modulo `L`.
* `New.ThetaTori.HasGoodReduction.normBall`: the theta functions of norm at most ‖f‖.
* `New.ThetaTori.HasGoodReduction.mem_of_mem_normBall` (from
  `New.ThetaTori.HasGoodReduction.exists_smul_thetaNorm_eq`): if f is also a theta function for an
  Appell–Humbert datum (L₀, B, ζ), L₀ ⊇ L, a module that contains the translates
  `New.RealComplexForm.thetaShift B u f` of f by the dual of L₀ contains the theta functions for
  (L₀, B, ζ) in the ball of f. The later results rest on this.
* `New.ThetaTori.HasGoodReduction.normBall_pow_pow`: if f is also a theta function for an
  Appell–Humbert datum (L₀, B, ζ) with L₀ ⊇ L/r, the r ^ j-th power of the ball of f is the ball of
  f ^ r ^ j.
* `New.ThetaTori.HasGoodReduction.finrank_reduction_eq`: the reduction of a finitely generated ball
  has dimension dim `New.RealComplexForm.thetaSpace`.

Notions from other files:
* `New.RealComplexForm.thetaShift`: The twisted translation by `a`, a complex-linear map on all
  functions `V → ℂ`: `thetaShift B a f z = exp (-(B a z + B a a / 2)) * f (z + a)`.
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.ThetaTori.IsAmpleType`: (L, B, χ) is an Appell–Humbert datum with positive Riemann form, and
  χ has finite order on L: χⁿ = 1 there for some n ≠ 0.

## Relation to the literature

Known result: Schur orthogonality for the theta group of a polarised complex torus. This is
`New.IsAppellHumbert.sum_shift_mul_shift`.

See also `Lib.Shimura.ThetaNormality.RiemannRelation` and
`Lib.Shimura.ComplexTheta.DimensionFormula`.
-/

/-!
## Orthogonality of theta translates and proportional orbit lattices

The translations `New.RealComplexForm.thetaShift B a` by the dual lattice
`New.RealComplexForm.dualLattice` act on the theta functions `New.RealComplexForm.thetaSpace`, a
space whose dimension is the square root of the index of `L` in the dual lattice. The results of
this section are for Appell–Humbert data (`New.IsAppellHumbert`) with positive Riemann form
(`New.IsPosRiemann`) on a full lattice `L`.
-/

namespace New

open _root_.Module _root_.LinearMap _root_.Fintype _root_.Function _root_.QuotientAddGroup _root_.ValuationRing

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B]

/-- Schur orthogonality for the translates of theta functions. Let translation by every point of
the dual lattice permute the points `a s`, `s ∈ T`, of the dual lattice modulo `L`. With
`U a = thetaShift B a`, theta functions satisfy `d * ∑ s, U (-a s) g z * U (a s) f w = |T| f z g w`,
where `d` is `Nat.sqrt` of the index of `L` in the dual lattice, the index being the square of the
dimension of the space of theta functions. -/
lemma IsAppellHumbert.sum_shift_mul_shift (T : Type*) [Fintype T] (a : T → B.dualLattice)
    (ha : ∀ t : ↥(RealComplexForm.dualLattice B), ∃ e : T ≃ T,
      ∀ s : T, (t + a s - a (e s)).val ∈ L)
    (f g : B.thetaSpace χ) (z w : V) :
    (L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup).sqrt *
        ∑ s : T, B.thetaShift (-a s) g z * B.thetaShift (a s) f w =
      card T * f.val z * g.val w := by
  -- The operator `Q : x ↦ ∑ s, thetaShiftEnd (-a s) x z • thetaShiftEnd (a s) f` commutes with the
  -- translations by the dual lattice, so it is a scalar `c` (Schur). Evaluating `Q g` at `w` gives
  -- the sum; the trace of `Q` gives `c`; the square root of the index is the dimension.
  have shift_cancel (s : V) (x : V → ℂ) : B.thetaShift (-s) (B.thetaShift s x) = x := by
    simpa using hB.thetaShift_thetaShift (-s) s (f := x)
  let Q : End ℂ (B.thetaSpace χ) :=
    ∑ s, ((proj z ∘ₗ B.thetaShift (-a s)).domRestrict _).smulRight (hB.thetaShiftEnd (a s) f)
  obtain ⟨c, hQ⟩ : ∃ c : ℂ, Q = c • 1 := by
    refine schur_lemma fun t ↦ ext fun x ↦ ?_
    obtain ⟨e, he_mem⟩ := ha t
    -- the term `s` of `thetaShift t (Q x)` is the term `e s` of `Q (thetaShift t x)`
    have term_eq (s : T) : B.thetaShift (-a s) x z • B.thetaShift t (B.thetaShift (a s) f) =
        B.thetaShift (-a (e s)) (B.thetaShift t x) z • B.thetaShift (a (e s)) f := by
      -- as `t + a s ≡ a (e s)` modulo `L`, on theta functions
      -- `thetaShift t ∘ thetaShift (a s) = κ • thetaShift (a (e s))`: translation by a further
      -- point of `L` only rescales them (`thetaShift_add_eq_smul_of_mem`)
      set l : V := (t + a s - a (e s)).val
      have sum_eq : t + a s = a (e s) + l := by simp [l]
      -- `κ` collects the factors of `thetaShift_thetaShift` and `thetaShift_add_eq_smul_of_mem`
      let κ : ℂ := Complex.exp (Real.pi * Complex.I * B.riemannForm t (a s)) *
        (Complex.exp (-(Real.pi * Complex.I * B.riemannForm (a (e s)) l)) * χ l)
      have hκ (y : V → ℂ) (hy : y ∈ B.thetaSpace χ) :
          B.thetaShift t (B.thetaShift (a s) y) = κ • B.thetaShift (a (e s)) y := by
        rw [hB.thetaShift_thetaShift, sum_eq, hB.thetaShift_add_eq_smul_of_mem hy _ (he_mem s),
          smul_smul]
      -- apply this to `f` and to `y = thetaShiftEnd (-a s) x`, for which
      -- `thetaShiftEnd (a s) y = x`
      have hx : B.thetaShift t x = κ • B.thetaShift (a (e s)) (B.thetaShift (-a s) x) := by
        rw [← hκ _ (hB.thetaShift_mem_of_mem_dualLattice (neg_mem (a s).property) x.property)]
        simpa using congrArg (B.thetaShift t) (shift_cancel (-a s) x).symm
      simp [hκ f f.property, hx, shift_cancel, smul_smul, mul_comm]
    -- reindex the sum by `e`
    have h_sum : ∑ s, B.thetaShift (-a s) x z • B.thetaShift t (B.thetaShift (a s) f) =
        ∑ s, B.thetaShift (-a s) (B.thetaShift t x) z • B.thetaShift (a s) f :=
      sum_equiv e _ _ term_eq
    simpa [Q, Subtype.ext_iff] using h_sum
  have h_finite : Module.Finite ℂ (B.thetaSpace χ) := hB.finite_thetaSpace
  have sum_eq : ∑ s, B.thetaShift (-a s) g z * B.thetaShift (a s) f w = c * g.val w := by
    simpa [Q] using congrArg (fun T : End ℂ (B.thetaSpace χ) ↦ (T g).val w) hQ
  -- each summand of `Q` has rank at most one, and its trace is
  -- `thetaShiftEnd (-a s) (thetaShiftEnd (a s) f) z = f z`
  have trace_eq : card T * f.val z = c * finrank ℂ (B.thetaSpace χ) := by
    simpa [Q, shift_cancel] using congrArg (trace ℂ (B.thetaSpace χ)) hQ
  rw [← hB.finrank_thetaSpace_sq, Nat.sqrt_eq', sum_eq, trace_eq, mul_left_comm, mul_assoc]

end New

/-!
## Balls of the theta norm under good reduction

Theta functions for (L, B, χ) on V carry a sup norm ‖f‖ = `New.ThetaTori.LatticeForm.thetaNorm`, the
supremum over the torsion points x of V/L of the valuation v of the value
`New.RealComplexForm.thetaShift B x f 0`. The standing hypothesis is
`New.ThetaTori.HasGoodReduction`: the datum is of ample type, the norm is multiplicative, a natural
number that is a v-unit maps the dual lattice `New.RealComplexForm.dualLattice` into L, and r > 1 is
a v-unit.
-/

namespace New.ThetaTori

open _root_.Module _root_.Submodule _root_.NNReal _root_.Valuation _root_.MvPolynomial _root_.GRHReadable.Set _root_.Set _root_.IsLocalRing _root_.Module.IsLocalRing

variable {ι V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} {B : LatticeForm L} {χ g : V → ℂ} {u : V} {f : V → ℂ}
  {v : Valuation ℂ ℝ≥0} {r a : ℕ} {M : Submodule v.valuationSubring (V → ℂ)} (R : Type*)
  {A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) (m : ℕ)

variable [IsFullRankLattice L]

namespace HasGoodReduction

variable (G : HasGoodReduction B χ v r)

include G

/-! ### Consequences of good reduction -/

attribute [local simp] _root_.GRHReadable.New.ThetaTori.HasGoodReduction.mem_normBall
omit [IsFullRankLattice L] in
/-- Good reduction passes from (B, χ) to (r ^ j • B, χ ^ r ^ j), with the same `v` and `r`. -/
lemma pow (j : ℕ) : HasGoodReduction (r ^ j • B) (χ ^ r ^ j) v r := by
  have h_amp : IsAmpleType (r ^ j • B) (χ ^ r ^ j) := G.nsmul (pow_ne_zero j G.one_lt.ne_bot)
  -- If N kills the dual for B modulo L, then N * r ^ j kills the dual for r ^ j • B, and it has
  -- valuation 1 because v r = 1.
  obtain ⟨N, hN_val, hN_kills⟩ := G.dual_torsion
  have h_tor : ∀ a ∈ (r ^ j • B).dualLattice, (N * r ^ j) • a ∈ L := fun a ha ↦ by
    simpa [mul_smul] using hN_kills _ (mem_dualLattice_nsmul.mp ha)
  exact { h_amp, G with dual_torsion := ⟨N * r ^ j, by simp [hN_val, G.val_eq_one], h_tor⟩ }

/-! ### Modules containing the translates of f; normal generation -/

/-! ### Reduction of a ball -/

end HasGoodReduction

end New.ThetaTori
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.SerreTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Absolute Frobenius, Serre's theorem on sections of powers, and projective embeddings

A line bundle (`New.LineBundle`) is an open cover `U i` with a cocycle `g i j`, and `L.picClass` is
its class in the additively written Picard group. `New.LineBundle.IsLinearSystem` says that the
transition functions behave like the affine coordinates `s j / s i` of a map to a projective space.
The file shows that the absolute `l ^ f`-Frobenius multiplies the class of a linear system by
`l ^ f`.

## Main definitions and results

* `New.Variety.absFrobenius f X`: the absolute `l ^ f`-Frobenius of a scheme `X` over a field of
  characteristic `l`. It acts on `B`-valued points through `x ↦ x ^ l ^ f` on `B`
  (`New.Variety.comp_absFrobenius`), commutes with all morphisms and fixes the underlying space.
* `New.Variety.eventually_span_coordSection`: let `N` be a projective embedding of an integral
  scheme over a field and `p` a base change to a noetherian ring. For large `m` the monomials of
  degree `m` in the coordinates span the sections of `(p^* N) ^ m`.
* The instance `New.isProper_pi`: the product in `Over S` of a finite family of proper schemes over
  `S` is proper over `S`.
* `New.Variety.HasProjEmbedding.of_isClosedImmersion_pi`: if finitely many `S`-schemes have
  projective embeddings over `S`, so does every closed subscheme of their fibre product.

Notions from other files:
* `New.LineBundle.pull`, `New.LineBundle.pow`: the pull-back of a line bundle along a morphism, and
  its `m`-th tensor power, whose charts are indexed by `m`-tuples of indices.
* `New.LineBundle.IsProjEmbedding`: a linear system on a proper scheme whose affine coordinates
  `g i j` separate the ring-valued points of each chart `U i` over the base.
* `New.Variety.coordSection`: the `j`-th coordinate `s j` of a linear system as a global section.
* `New.ThetaTori.formSpan R x m`: the values at a family `x` of the forms of degree `m` over `R`.

## Relation to the literature

Known result: a case of the surjectivity half of Serre's theorem on sections of powers of a
projective embedding.
-/

universe u v

/-! ## Finite products of proper schemes -/

section ProperProduct

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.MorphismProperty

/-- A finite product of proper schemes over `S` is proper over `S`. -/
instance New.isProper_pi {S : Scheme} {J : Type*} [Finite J] {A : J → Over S}
    [h : ∀ l : J, IsProper (A l).hom] : IsProper (∏ᶜ A).hom := by
  -- Form the product in the category of proper schemes over `S`; the forgetful functor to
  -- `Over S` preserves it.
  let P : MorphismProperty Scheme := @IsProper
  have : P.HasOfPostcompProperty @IsProper :=
    HasOfPostcompProperty.of_le P @IsSeparated @IsProper.toIsSeparated
  let A' (l : J) : P.Over ⊤ S := ⟨A l, h l⟩
  let e := PreservesProduct.iso (Over.forget P ⊤ S) A'
  exact (P.over_iso_iff e).mp (∏ᶜ A').prop

end ProperProduct

/-!
## Projective embeddings of composites and products

The property `New.Variety.HasProjEmbedding` (proper, with a finite linear system that separates
points over the base) passes to composites.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.LineBundle _root_.CategoryTheory.Limits

/-- If an `S`-scheme `W` has a closed immersion over `S` into the fibre product of finitely many
`S`-schemes `A l`, each with a projective embedding over `S` (proper, with a finite linear system
that separates points), then `W` has a projective embedding over `S`. -/
lemma HasProjEmbedding.of_isClosedImmersion_pi {S : Scheme} {ι : Type} {W : Over S} [Finite ι]
    {A : ι → Over S}
    (i : W ⟶ ∏ᶜ A) [IsClosedImmersion i.left] [h : ∀ l : ι, HasProjEmbedding (A l).hom] :
    HasProjEmbedding W.hom := by
  choose κ N _ hN using fun l ↦ (hasProjEmbedding_iff (A l).hom).1 (h l)
  have := Fintype.ofFinite ι
  -- The Segre product embeds the fibre product; restrict it to the closed subscheme `W`.
  have h_prod : (LineBundle.pi fun l ↦ (N l).pull (Pi.π A l).left).IsProjEmbedding (∏ᶜ A).hom :=
    isProjEmbedding_pi (Pi.π A) hN (Pi.hom_ext _ _)
  rw [← i.w]
  exact ⟨h_prod.comp i.left⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.HolomorphicFamilies
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Holomorphic families of complex points, jets, uniformisations and theta coordinates

Except in `New.Uniformisation.hasSignature_iff`, where `O` is any commutative ring acting on `A`,
`O` is a valuation ring with fraction field `ℂ` (`New.ValuativeArc`), for example `ℂ` itself. This
file develops calculus for families of complex points of schemes over `O` without an
analytification: holomorphic families, jets and a chain rule. These notions are applied to a
uniformisation `V / L ≅ A(O)` of a commutative group scheme `A`, which yields a count of its torsion
points. The file also treats linear systems whose homogeneous coordinates are theta functions, and
their behaviour under operations on line bundles.

## Main definitions and results

* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: jets exist and are
  unique, and they obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`: on a smooth commutative group scheme, if `n • φ`
  is constant to first order in a direction, for some `n ≠ 0`, then so is `φ`.
* `New.Uniformisation.hasSignature_iff`: the condition `New.HasSignature` on the matrices of the
  action of `O` in algebraic coordinates holds iff the space `V` of a uniformisation has a common
  eigenvector `Y ≠ 0` of the maps `F a`, with eigenvalues `ρ a`, such that `F b - ρ c` maps `V` into
  the line of `Y`.
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: pull-back, power, translation and tensor product.
* `New.HasThetaCoords.riemannForm_eq_of_isFrame`: if `N ⊗ M⁻¹` has a frame, the Riemann forms and
  the multipliers of `N` and `M` agree, and along the family the frame is a constant times
  exp((B − B′)(z, z)/2)·θ′/θ.

Notions from other files:
* `New.PointFn`: a function on the points of a scheme X; it assigns to each point Spec R → X, for
  every ring R, an element of R, with no compatibility required.
* `New.LandsIn`: the point t : Spec R → X lands in the open U when all of Spec R maps into U.
* `New.IsAppellHumbert`: Appell–Humbert data (B, χ) for a lattice L: Re B is symmetric, and on L one
  has |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), where E(u, v) = Im(B(u, v) − B(v, u))/(2π) is
  the Riemann form of B (`New.RealComplexForm.riemannForm`).
* `New.RealComplexForm.thetaSpace`: the entire functions f on V with f(z + l) = χ(l)·exp(B(l,
  z) + B(l, l)/2)·f(z) for l in L.
* `New.LineBundle.IsHomogeneousCoords`, `New.LineBundle.IsLinearSystem`: v is a vector of
  homogeneous coordinates of the point t for the line bundle N when t lands in the chart U_j exactly
  when v_j is a unit, and then g_jk(t) = v_k/v_j. N is a linear system when each transition function
  g_ij is regular on U_i and zero at the points outside U_i, and the g_ij(t), j varying, are
  homogeneous coordinates of every point t of U_i.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ArcExtension` for sources.
-/

noncomputable section

namespace New

/-!
## Complex points over a valuation ring, holomorphic families and uniformisations

The analytic vocabulary for schemes over a valuation ring `O` with fraction field `ℂ`
(`New.ValuativeArc`; the case `O = ℂ` is included).
-/

section Uniformisation

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.New.PointFn

/-! ### Valuation rings of `ℂ` and sections over them -/

open _root_.GRHReadable.New.ValuativeArc _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.UniversallyClosed _root_.CategoryTheory.CartesianMonoidalCategory

/-! ### Holomorphic families of points and their jets -/

/-! ### Uniformisations and theta coordinates -/

end Uniformisation

/-!
## Germs, jets and tangent vectors of families of complex points

Families `φ` of complex points of a scheme are treated without an analytification. Sections over an
open set are functions on ring-valued points (`New.PointFn.ofSection`), and they are pulled back
along `φ`. For `New.HolomorphicAt`, `Q` is analyticity at `w₀`.

* `New.HasGermAt.of_isHomogeneousCoords`, `New.HasGermAt.of_jointly_mono`: on a projective scheme,
  `HasGermAt` can be tested on homogeneous coordinates (`New.LineBundle.IsHomogeneousCoords`) or on
  maps that separate points.
* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: a holomorphic
  family has exactly one jet for each linear map on differentials, and jets obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`, `New.Uniformisation.hasSignature_iff`: on a
  smooth commutative group scheme, if `n • φ` is constant to first order in a direction for some
  `n ≠ 0`, so is `φ`; and the signature condition on the tangent action can be read on the space
  of a uniformisation.
-/

section HolomorphicFamily

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.CartesianMonoidalCategory _root_.Filter _root_.Topology _root_.CommRingCat _root_.TrivSqZeroExt _root_.GRHReadable.New.Variety _root_.AlgebraicGeometry.Spec _root_.GRHReadable.New.PointFn _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.ContinuousLinearMap _root_.GRHReadable.Matrix _root_.Matrix

attribute [local instance low] Fintype.ofFinite

/-! ### Germs of families of points -/

section Germs

variable {X Y : Scheme} {ι : Type} {T : Type*} {U : X.Opens} {Q : (T → ℂ) → Prop}
  {N : LineBundle X ι} [TopologicalSpace T] {φ : T → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : T}

/-- Every function in `Q` is continuous at `w₀`. `Q` also contains every function that near `w₀` is
an analytic function of finitely many functions in `Q`. -/
class GermClass (Q : (T → ℂ) → Prop) (w₀ : T) where
  /-- A finite family `p` of functions in the class is continuous at `w₀`, and the class contains
  every function that agrees near `w₀` with `g ∘ p` for some `g` analytic at `p w₀`. -/
  comp {ι : Type} [Fintype ι] {p : T → ι → ℂ} : (∀ i : ι, Q (p · i)) →
    ContinuousAt p w₀ ∧
      ∀ {g : (ι → ℂ) → ℂ} {f : T → ℂ}, AnalyticAt ℂ g (p w₀) → g ∘ p =ᶠ[𝓝 w₀] f → Q f

end Germs

variable {X Y S : Scheme} {P : Type _} [FinComplexSpace P] {s : X ⟶ S}
  {φ ψ : P → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : P} {V M : Type}
  {A : Over (Spec (CommRingCat.of ℂ))} [FinComplexSpace V] [AddObj A]
  (u : Uniformisation (O := ℂ) A V) [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M]
  [IsCentralScalar ℂ M] {ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M}
  {τ τ' : Spec (CommRingCat.of (TrivSqZeroExt ℂ M)) ⟶ X} {v₀ : V}
  {b : Spec (CommRingCat.of ℂ) ⟶ S} {g : V → P}

instance instGermClassAnalyticAtComplex : GermClass (AnalyticAt ℂ · w₀) w₀ where
  comp h_analytic :=
    ⟨(AnalyticAt.pi h_analytic).continuousAt, fun hg ↦ (hg.comp (.pi h_analytic)).congr⟩

/-! ### Immersions and tangent vectors of group schemes -/

end HolomorphicFamily

end New

/-!
## Linear lifts, lattice indices and counting torsion points

A uniformisation (`New.Uniformisation`) identifies the sections of A with V modulo its period
lattice `lattice`, the kernel of `expMap`.

* `New.Uniformisation.linear_ext`: a continuous ℂ-linear map into V is determined by its composite
  with the uniformising map.
* `New.relIndex_comap_eq_det_mul_conj_det`: for an injective ℂ-linear F preserving a lattice L, the
  index of L in F⁻¹(L) is |det F|².
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
-/

section TorsionOfTorus

open _root_.Int _root_.Complex _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.LinearMap _root_.ComplexConjugate _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Module

namespace New

variable {O : Type} [CommRing O] [ValuativeArc O]
  {A : Over (AlgebraicGeometry.Spec (CommRingCat.of O))} [AddObj A] {V : Type} {V' : Type*}
  [FinComplexSpace V] [FinComplexSpace V'] (u : Uniformisation (O := O) A V)

/-- Let L be a lattice in a finite-dimensional complex space V and F an injective ℂ-linear
endomorphism of V with F(L) ⊂ L. Then the index of L in F⁻¹(L) equals det F times its
complex conjugate, that is |det F|². -/
lemma relIndex_comap_eq_det_mul_conj_det {L : Submodule ℤ V} [IsFullRankLattice L] {F : V →ₗ[ℂ] V}
    (hF_mem : ∀ z ∈ L, F z ∈ L) (hF_inj : Function.Injective F) :
    relIndex L.toAddSubgroup (L.toAddSubgroup.comap F) = F.det * conj F.det := by
  -- Take a `ℤ`-basis `b` of `L`. Its preimage `b'` under `F` is a basis of `F⁻¹ L`, and the matrix
  -- of `b` in `b'` is the matrix of `F` in `b`. So the index is the absolute value of the real
  -- determinant of `F`, which is `|det F|²`.
  let b : Basis (Fin (finrank ℤ L)) ℤ L := finBasis ℤ L
  let Φ : V ≃ₗ[ℤ] V := (LinearEquiv.ofInjectiveEndo F hF_inj).restrictScalars ℤ
  let b' : Basis (Fin (finrank ℤ L)) ℤ (L.comap Φ.toLinearMap) := b.map (Φ.ofSubmodule' L).symm
  let M : Matrix (Fin (finrank ℤ L)) (Fin (finrank ℤ L)) ℤ :=
    b'.toMatrix fun i ↦ ⟨b i, hF_mem (b i) (b i).prop⟩
  -- `b` is read as a basis of `L.toAddSubgroup.toIntSubmodule`.
  have h_index : relIndex L.toAddSubgroup (L.toAddSubgroup.comap F) = M.det.natAbs := by
    erw [relIndex_eq_natAbs_det _ _ hF_mem b b']
    rfl
  let bℝ : Basis (Fin (finrank ℤ L)) ℝ V := b.ofZLatticeBasis ℝ
  have h_matrix : M.map (↑) = toMatrix bℝ bℝ (F.restrictScalars ℝ) := by
    ext i j
    have h_image : Φ.ofSubmodule' L ⟨(b j : V), hF_mem (b j) (b j).prop⟩ =
        ⟨F (b j), hF_mem (b j) (b j).prop⟩ := rfl
    simpa [bℝ, M, b', Basis.toMatrix_apply, toMatrix_apply, h_image] using
      (b.ofZLatticeBasis_repr_apply ℝ L ⟨F (b j), hF_mem (b j) (b j).prop⟩ i).symm
  have h_det : (M.det : ℝ) = normSq F.det := by
    rw [cast_det, h_matrix, det_toMatrix, det_restrictScalars, Algebra.norm_complex_apply]
  rw [h_index, mul_conj, ← abs_of_nonneg (normSq_nonneg _), ← h_det]
  simp [← cast_abs]

end New

end TorsionOfTorus

/-!
## Theta coordinates under operations on line bundles

Line bundles `New.LineBundle` are given by a cover and a cocycle; a section `w` is a family of
functions on points, one for each chart, and a frame is a section that vanishes nowhere.

* `New.Uniformisation.atGeneric_add`, `New.Uniformisation.atGeneric_add_of_mem`: on complex
  points the uniformising map turns addition into translation and is periodic for its lattice.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: theta coordinates under pull-back, powers, translation and tensor
  product.
* `New.HasThetaCoords.exists_theta_of_isSection`: a section of `N ⊗ M⁻¹` is given by a theta
  function of the quotient type.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ArcExtension
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Uniformisations over an arc: theta coordinates, Weil pairing and extension of maps

Let `A` be an abelian scheme over an arc `O` (`New.ValuativeArc`, a valuation ring with fraction
field `ℂ`). Let `u : V / Λ ≅ A(O)` be a uniformisation (`New.Uniformisation`) with `Λ = u.lattice`,
and let `L` be a linear system whose coordinates are theta functions (`New.HasThetaCoords`).
Sections of `L` are read as functions on `V`. Lifts of translations then act by twisted
translations, and their commutators are given by the Weil pairing. With these tools, an additive map
`s' : V → A'(O)` that kills `Λ` and has theta coordinates is shown to come from a morphism `A ⟶ A'`
over `O`, not only over `ℂ`.

## Main definitions and results

* `New.Variety.isSeparatingFamily_atGeneric_of_surjective`: the complex points `New.atGeneric` of
  the sections are dense in `A`.
* `New.Variety.thetaEval`, `New.Variety.exists_theta_evaluation`: `H⁰(L)` embeds in the
  functions on `V`, and lifts of translations (`New.Variety.IsTranslationLift`) act by multiples
  of the twisted translations `New.RealComplexForm.thetaShift`.
* `New.Variety.lift_commutator_iff_weil_pairing`: the commutator of two lifts is given by the
  Riemann phase `New.RealComplexForm.riemannPhase`.
* `New.Variety.exists_sections_of_translation_stable`: one scalar puts a finite family of theta
  functions in a stable `O`-module. No orbit of the dual lattice consists only of common zeros.
* `New.Variety.exists_section_of_hasThetaCoords`: a section of `π : A' ⟶ A` through the points
  `s' z`.
* `New.Variety.exists_hom_of_hasThetaCoords`: a homomorphism `A ⟶ A'`, obtained from its graph in
  `A × A'`.

Notions from other files:
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.LineBundle.H0`: The R-module of global sections of L, for a scheme X over R; a section `r`
  has a component `r.val i` (a `New.PointFn`) in each chart `i`.
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.Variety.IsTranslationLift`: The R-linear endomorphism Φ of H⁰(L) is pull-back along the
  translation t_z by the section z followed by some isomorphism t_z^*L ≅ L.

## Relation to the literature

Known result: Homomorphisms and line bundles of abelian schemes extend from the generic fibre. Here
only maps of complex tori that multiply a theta polarisation by an integer are treated, where the
kernel of the polarisation is killed by a unit of the ring, over any valuation ring of the complex
numbers (not noetherian, any rank). The map and the identity of line bundle classes extend together,
and points extend by properness. Source: S. Bosch, W. Lütkebohmert, M. Raynaud, Néron Models (1990),
1.2/8 and 4.4/1; G. Faltings, C.-L. Chai, Degeneration of Abelian Varieties (1990), I.2.7; L.
Moret-Bailly, Pinceaux de variétés abéliennes, Astérisque 129 (1985), II.3.5.

See also `Lib.Shimura.IntegralModel.UniversalFamily` and `Lib.Shimura.Uniformisation.AppellHumbert`.
-/

namespace New.Variety

section SectionComponents

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} {L : LineBundle X ι} {R : Type} [CommRing R]
  [X.Over (Spec ⟨R⟩)]

/-- A component `r.val i` of a global section vanishes at the points outside the chart `i`. -/
lemma _root_.GRHReadable.New.LineBundle.H0.val_eq_zero_of_not_landsIn (r : L.H0 R) (i : ι)
    (A : CommRingCat) (t : Spec A ⟶ X) (h_out : ¬LandsIn t (L.opens i)) : r.val i A t = 0 :=
  r.prop.right i A t h_out

end SectionComponents

/-! ## Sections along a uniformisation as theta functions -/

/-!
## Extension of linear maps to sections and homomorphisms over an arc

`New.HasThetaCoords` says that the coordinates of a linear system at the complex points
`New.atGeneric` are theta functions of type `(B, χ)`. Standing hypotheses: `N` has such coordinates
along `u.expMap`, and the Riemann form of `B` is positive (an instance `IsPosRiemann B`). Further,
`n` is a unit of `O`, and every `a` in the dual lattice of `B` has `n • a ∈ u.lattice`, and the
translation by `u.expMap a` lifts to `N`. Also `s'` kills `u.lattice`, `A'` is proper over `O`, and
`M` is a projective embedding of `A'`.
-/

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AdelicFrames
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic frames over a CM field, torsion classes, period lattices and period maps

This file develops the linear algebra over a CM field `E` used to count points. `New.CMBase E` fixes
a CM type `Φ` and a base infinite place `v₀`, where the signature condition is imposed.
`New.AdelicTorsion E n` is `(𝔸f E / Ô E)ⁿ`, an adelic model of `(E / 𝓞 E)ⁿ`. Here `𝔸f E` is the ring
of finite adeles and `Ô E` the ring of integral finite adeles. `New.Variety.torsionClass` is the
class map. Adelic frames give lattices of rational vectors in `(E ⊗ ℝ)ⁿ`, which are shown to be
discrete and full. A complex matrix gives a complex structure on this space.

## Main definitions and results

* `New.Variety.IsFrameFor β x`: `xᴴ β x` is a scalar matrix `ε • 1` with `ε` a unit of `Ẑ = Ô ℚ`.
* `New.Variety.IsSignedFrame x J`: `x` is a frame of some `β` that is positive definite at every
  infinite place other than `v₀`, with `β J` positive definite at `v₀`.
* `New.Variety.ModuliPoint`: points `(x, J, P)` at infinite level, with the action
  `New.Variety.ModuliPoint.act` and the isomorphisms `New.Variety.ModuliPoint.IsLevelIso` at a level
  `K`.
* `New.Variety.IsPeriodMap`: a map onto a complex vector space that carries the complex structure
  `i J` at `v₀` and `i` at the other infinite places to multiplication by `i`.
* `New.Variety.exists_matrix_torsionClass_eq`: an `𝓞 E`-linear map `Eⁿ → AdelicTorsion E n` is
  `y ↦ torsionClass (h y)` for an adelic matrix `h`, found by compactness of `Ô`.

Notions from other files:
* `𝔸f E`, `Ô E`: the finite adeles of `E` and the integral ones (the product of the completions of
  `𝓞 E`); `finAdeleIncl ℚ E` maps the finite adeles of `ℚ` into those of `E`.
* `New.CMType E`: a CM type, a complex embedding `Φ w` for every infinite place `w` of `E`;
  `FinComplexSpace V`: `V` is a finite-dimensional complex vector space with its topology.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.IntegralModel.TowerExistence`
for sources.
-/

noncomputable section

/-!
## Adelic frames, the similitude group and the signature condition

* `New.Variety.GU`, `New.Variety.GUPlus`: the finite adelic similitudes, and those whose inverse is
  integral.
* `New.Variety.IsSignedFrame.mul`: `New.Variety.IsSignedFrame x J` is kept by
  `(x, J) ↦ (z x g, z J z⁻¹)` for `z ∈ GL_n(E)` and a similitude `g`.
-/

section Frames

open _root_.NumberField _root_.ConjAct _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.ComplexOrder _root_.Pointwise

namespace New

export CMBase (v₀)

end New

end Frames

/-!
## Torsion classes of adelic vectors

* `New.torsionClass_eq_iff`: two vectors have the same class exactly when their difference is
  integral at every entry.
-/

/-!
## Points at infinite level, period lattices and period maps

The dictionary between adelic data and complex tori.
-/

/-!
## Lattices of rational vectors with given torsion class

Rational vectors `y ∈ Eⁿ` have a torsion class `New.Variety.frameTorsionClass g y`, the class of
`g⁻¹ y` in `(𝔸_f / Ô)ⁿ`, and an image `New.Variety.toRealVectors y` in `(E ⊗ ℝ)ⁿ` by the CM type.
-/

section PeriodLattice

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Function _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

namespace New.Variety

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {g g' : GL n (𝔸f E)}
  {V : Type} {S : AddSubgroup (AdelicTorsion E n)} {A : Matrix n n E} {y : n → E}
  [FinComplexSpace V] {Q : RealVectors E n ≃L[ℝ] V}

/-! ### The embedding by the CM type and the lattices -/

/-- If `g'⁻¹ A g` is integral, then `A` maps the lattice `Eⁿ ∩ g Ôⁿ` into `Eⁿ ∩ g' Ôⁿ`. -/
lemma realVecAction_mem_frameLattice {P : RealVectors E n}
    (h_int : ∀ i j : n,
      ((g'⁻¹ : GL n (𝔸f E)) * A.map (algebraMap E (𝔸f E)) * (g : Matrix n n (𝔸f E))) i j ∈ Ô E)
    (hP : P ∈ frameLattice g) :
    realVecAction A P ∈ frameLattice g' := by
  -- `P` is the CM embedding of a rational vector `y` with `g⁻¹ y` integral.
  obtain ⟨y, hy, rfl⟩ : ∃ y : n → E,
      frameTorsionClass g y ∈ (⊥ : AddSubgroup (AdelicTorsion E n)) ∧ toRealVectors y = P := hP
  have hy_zero : torsionClass (frameCoords g y) = 0 := by simpa [frameTorsionClass_apply] using hy
  -- The coordinates of `A *ᵥ y` in the frame `g'` are the integral matrix of `h_int` applied to
  -- the coordinates of `y` in the frame `g`.
  have hAy : frameTorsionClass g' (A *ᵥ y) ∈ (⊥ : AddSubgroup (AdelicTorsion E n)) := by
    simpa [frameTorsionClass, frameCoords, LinearMap.compLeft, comp_def, RingHom.map_mulVec] using
      torsionClass_mulVec_eq_zero h_int hy_zero
  exact ⟨A *ᵥ y, hAy, realVecAction_toRealVectors.symm⟩

end New.Variety

end PeriodLattice

/-!
## Period maps: dimension, conjugation and complex multiplication

Linear algebra of a period map `Q : (E ⊗ ℝ)ⁿ ≃ V`, a real isomorphism from
`New.Variety.RealVectors E n` onto a complex vector space.

* `New.Variety.IsPeriodMap.ratConj_eq`: a complex linear map induced by `z ∈ GL n E` conjugates the
  two complex structures.
-/

/-! ## Linear maps to the adelic torsion module -/

end
end GRHReadable
end


