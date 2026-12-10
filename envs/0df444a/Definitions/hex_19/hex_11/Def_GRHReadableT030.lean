-- Prove2me | Definitions.hex_19.hex_11.Def_GRHReadableT030
-- name    : GRHReadableT030
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:11:50.425158+00:00
-- url     : https://prove2.me/theorems/1911e4b7-ef07-59b6-9928-fc8cae5589ef
-- title:
--   Definitions bundle GRHReadableT030 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 73 declarations of that development: 10 definitions, 1 inductive type or structure, 3 instances and 59 theorems. The definitions and types are `GRHReadable.New.ThetaTori.IsIntegralCoords`, `GRHReadable.New.ThetaTori.LatticeForm.HasShiftBound`, `GRHReadable.New.ThetaTori.formSpan`, `GRHReadable.New.Variety.AllSpecializeTo`, `GRHReadable.New.Variety.Cocycle.cohomClass`, `GRHReadable.New.Variety.CutsOutLocus.IsNoetherNormalization`, `GRHReadable.New.Variety.CutsOutLocus.IsNoetherNormalization.GaloisClosure`, `GRHReadable.New.Variety.cup`, `GRHReadable.New.Variety.witnessed.cocycleClass`, `GRHReadable.New.Variety.witnessed.fromRel`, `GRHReadable.New.Variety.witnessed.universalClass`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.Cohomology.PointClass.NoetherNormalization`, `Lib.General.Geometry.GeometricPoints`, `Lib.PadicComparison.Completion`, `Lib.PadicComparison.HodgeTate.ExtCocycles`, `Lib.Shimura.AbelianScheme.Pairings`, `Lib.Shimura.AbelianScheme.TangentCoordinates`, `Lib.Shimura.ComplexTheta.DimensionFormula`, `Lib.Shimura.GoodReduction.TorsionSizes`, `Lib.Shimura.ThetaGroup`, `Lib.Shimura.ThetaNormality.NormalGeneration`, `Lib.Shimura.Uniformisation.AdelicFrames`, `Lib.Shimura.Uniformisation.HolomorphicFamilies`.
--
--   **Imports.** It imports the bundles `GRHReadableT014`, `GRHReadableT016`, `GRHReadableT017`, `GRHReadableT018`, `GRHReadableT020` and `GRHReadableT021` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT041`, `GRHReadableT042` and `GRHReadableT043`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_2b.hex_b9.Def_GRHReadableT014
import Definitions.hex_60.hex_ea.Def_GRHReadableT016
import Definitions.hex_8f.hex_d6.Def_GRHReadableT017
import Definitions.hex_e6.hex_a9.Def_GRHReadableT018
import Definitions.hex_20.hex_40.Def_GRHReadableT020
import Definitions.hex_50.hex_11.Def_GRHReadableT021

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesRelFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.relFreeAb.map_comp_map _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.BijectiveUpTo end GRHReadable.New.Variety.BijectiveUpTo
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.IsCohomEquiv end GRHReadable.New.Variety.IsCohomEquiv
namespace GRHReadable.New.Variety.IsPointwiseSurjective end GRHReadable.New.Variety.IsPointwiseSurjective
namespace GRHReadable.New.Variety.abCoker end GRHReadable.New.Variety.abCoker
namespace GRHReadable.New.Variety.cech end GRHReadable.New.Variety.cech
namespace GRHReadable.New.Variety.fibreProd end GRHReadable.New.Variety.fibreProd
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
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

section WitnessCocycles

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.FreeAbelianGroup _root_.QuotientAddGroup _root_.Fin _root_.CategoryTheory.ShortComplex _root_.GRHReadable.New.Variety.abCoker _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.freeAb

variable {C : Type _} [Category C] {m n : ℕ} {V L : C ⥤ Type _} (R : Subfunctor (V ⊗ L))

-- Needed: without it, instance search fails on the quotient groups in
-- `shortExact_boundaryFromCoker` and several later steps fail.
set_option backward.isDefEq.respectTransparency false

/-! ### The complex of points with witnesses -/

namespace witnessed

lemma proj_comp_boundaryFromCoker (m : ℕ) :
    π (boundary R (m + 1)) ≫ boundaryFromCoker R m = boundary R m :=
  rfl

variable {R}

variable {U : Subfunctor V} (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
  {F : AbFunctor C} {C' : Type 1} [Category C'] {F' : AbFunctor C'} {V' L' : C' ⥤ Type _}
  {R' : Subfunctor (V' ⊗ L')} {U' : Subfunctor V'}
  (hU' : ∀ A : C', ∀ x ∈ U'.obj A, ∃ l : L'.obj A, (x, l) ∈ R'.obj A)

/-! ### The class of a cocycle -/

/-- The map `x ↦ [x]` from `ℤ[V]/ℤ[U]` to the chains without witnesses modulo boundaries. It is
well defined because every point of `U` has a witness. -/
def fromRel : relFreeAb U ⟶ abCoker (boundary R 0) :=
  desc (freeAb.map (noWitness R).inv ≫ π (boundary R 0))
    (freeAb.hom_ext fun A x ↦ proj_boundary_of_eq_zero (hU A x.val x.property))

/-- The universal class in degree `n`, with coefficients in the chains with `n` witnesses modulo
boundaries. In degree `0` it is the map `fromRel hU`; each further degree composes with the
extension class of the short exact sequence `shortExact_boundaryFromCoker`. -/
def universalClass : ∀ n : ℕ, H (relFreeAb U) (abCoker (boundary R n)) n
  | 0 => mk₀ (fromRel hU)
  | n + 1 => (universalClass n).comp shortExact_boundaryFromCoker_π.extClass rfl

lemma universalClass_zero : universalClass hU 0 = mk₀ (fromRel hU) :=
  rfl

lemma universalClass_succ (n : ℕ) :
    universalClass hU (n + 1) =
      (universalClass hU n).comp shortExact_boundaryFromCoker_π.extClass rfl :=
  rfl

/-- The class of a cocycle. A cocycle of degree `n` is a map `y` to `F` from the chains with `n`
witnesses modulo boundaries. Its class in `Extⁿ(ℤ[V]/ℤ[U], F)` is the push-forward of
`universalClass hU n` along `y`. -/
def cocycleClass : (abCoker (boundary R n) ⟶ F) →+ H (relFreeAb U) F n :=
  AddMonoidHom.mk' (fun y ↦ H.push (relFreeAb U) y n (universalClass hU n))
    (by simp [H.push, mk₀_add])

lemma cocycleClass_apply (y : abCoker (boundary R n) ⟶ F) :
    cocycleClass hU y = push (relFreeAb U) y n (universalClass hU n) :=
  rfl

/-! ### Naturality -/

/-- Classes of cocycles are carried along an exact functor `Φ`. Let the maps `q m` send chains
with `m` witnesses for `R'` to the image under `Φ` of the chains with `m` witnesses for `R`,
compatibly with reindexing and, in degree `0`, with `α`. Then a cocycle `y` for `R` induces a
cocycle `y'` for `R'`, and the class of `y`, moved along `Φ`, `β` and `α`, is the class of `y'`. -/
lemma map_cocycleClass (Φ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] (β : Φ.obj F ⟶ F')
    {α : relFreeAb U' ⟶ Φ.obj (relFreeAb U)}
    (q : ∀ m : ℕ, freeAb.obj (witnessed R' m) ⟶ Φ.obj (freeAb.obj (witnessed R m)))
    (h_deg_zero : ∀ (A : C') (x : V'.obj A),
      (α ≫ Φ.map (fromRel hU)).app A (relFreeAb.mk U' x) =
        (q 0 ≫ Φ.map (π (boundary R 0))).app A (of ((noWitness R').inv.app A x)))
    (h_reindex : ∀ (m n : ℕ) (g : Fin m → Fin n),
      freeAb.map (reindexWitness R' g) ≫ q m = q n ≫ Φ.map (freeAb.map (reindexWitness R g)))
    (y : abCoker (boundary R n) ⟶ F) :
    ∃ y' : abCoker (boundary R' n) ⟶ F',
      π (boundary R' n) ≫ y' = q n ≫ Φ.map (π (boundary R n) ≫ y) ≫ β ∧
      H.map F' α n (H.push (Φ.obj (relFreeAb U)) β n ((cocycleClass hU y).mapExactFunctor Φ)) =
        cocycleClass hU' y' := by
  -- The maps `q m` commute with the boundaries, so they descend to maps `k m` of the cokernels.
  -- They form maps of the short exact sequences `shortExact_boundaryFromCoker`. Naturality of
  -- `extClass` and induction on `n` show that `universalClass hU n` is carried to the
  -- push-forward of `universalClass hU' n` along `k n`.
  have h_bd (m : ℕ) :
      boundary R' m ≫ q m = q (m + 1) ≫ Φ.map (π _) ≫ Φ.map (boundaryFromCoker R m) :=
    calc
      _ = q (m + 1) ≫ Φ.map (boundary R m) := by
        simp [boundary, Preadditive.sum_comp, Preadditive.comp_sum, h_reindex]
      _ = q (m + 1) ≫ Φ.map (π _) ≫ Φ.map (boundaryFromCoker R m) := by
        rw [← Φ.map_comp, proj_comp_boundaryFromCoker]
  let k (m : ℕ) : abCoker (boundary R' m) ⟶ Φ.obj (abCoker (boundary R m)) :=
    abCoker.desc (q m ≫ Φ.map (π _))
      (by simp [reassoc_of% h_bd, ← Φ.map_comp, shortExact_boundaryFromCoker.1])
  have h_cl (n : ℕ) : H.map _ α n ((universalClass hU n).mapExactFunctor Φ) =
      push _ (k n) n (universalClass hU' n) := by
    induction n with
    | zero =>
      simpa [universalClass_zero, H.map, H.push, mapExactFunctor_mk₀] using
        congrArg mk₀ (relFreeAb.hom_ext h_deg_zero)
    | succ n ih =>
      have hS := (shortExact_boundaryFromCoker (R := R) (m := n)).2
      have hS' := (shortExact_boundaryFromCoker (R := R') (m := n)).2
      have h_nat : hS'.extClass.comp (mk₀ (k (n + 1))) rfl =
          (mk₀ (k n)).comp (hS.map_of_exact Φ).extClass rfl :=
        hS'.extClass_naturality (hS.map_of_exact Φ)
          ⟨k (n + 1), q n, k n, (cancel_epi (π _)).1 (h_bd n).symm, rfl⟩
      have h_ih : (mk₀ α).comp ((universalClass hU n).mapExactFunctor Φ) n.zero_add =
          (universalClass hU' n).comp (mk₀ (k n)) rfl := ih
      -- Unfold one splicing step on both sides; `h_nat` moves `k` past the extension class.
      simp [universalClass_succ, ← comp_assoc (h₁₂ := n.zero_add), h_ih, h_nat, H.map, H.push,
        mapExactFunctor_comp, mapExactFunctor_extClass]
  refine ⟨k n ≫ Φ.map y ≫ β, ?_, ?_⟩
  · have h_proj : π (boundary R' n) ≫ k n = q n ≫ Φ.map (π (boundary R n)) := rfl
    rw [reassoc_of% h_proj, Φ.map_comp_assoc]
  · simpa [H.map, H.push, cocycleClass_apply, mapExactFunctor_comp, mapExactFunctor_mk₀] using
      congrArg (H.push _ (Φ.map y ≫ β) n) (h_cl n)

/-- Pull-back of the class of a cocycle along a comparison `c`. Let `u` map points and `v` map
witnesses so that the relation `R'` goes to `R`, and let `α` be induced by `u`. If the cocycle
`y'` is `y` read through `u` and `v` and followed by the coefficient map of `c`, then the class of
`y` pulls back to the class of `y'`. -/
lemma pull_cocycleClass (c : Comparison F F') (u : V' ⟶ c.functor ⋙ V) (v : V' ⊗ L' ⟶ c.functor ⋙ L)
    (hR : ∀ A : C', ∀ x ∈ R'.obj A, (u.app A x.1, v.app A x) ∈ R.obj (c.functor.obj A))
    {y : abCoker (boundary R n) ⟶ F} {y' : abCoker (boundary R' n) ⟶ F'}
    (hy : ∀ (A : C') (t : (witnessed R' n).obj A),
      c.coeffHom.app A ((π (boundary R n) ≫ y).app (c.functor.obj A)
          (of ⟨(u.app A t.1.1, fun i : Fin n ↦ v.app A (t.1.1, t.1.2 i)),
            fun i : Fin n ↦ hR A _ (t.2 i)⟩)) =
        (π (boundary R' n) ≫ y').app A (of t))
    {α : relFreeAb U' ⟶ c.functor ⋙ relFreeAb U}
    (hα : ∀ (A : C') (x : V'.obj A),
      α.app A (relFreeAb.mk U' x) = relFreeAb.mk U (u.app A x)) :
    c.pull α n (cocycleClass hU y) = cocycleClass hU' y' := by
  -- `u` and `v` map a point with witnesses for `R'` to a point with witnesses for `R`.
  let q (m : ℕ) : witnessed R' m ⟶ c.functor ⋙ witnessed R m :=
    { app A := ↾fun t ↦
        ⟨(u.app A t.1.1, fun i ↦ v.app A (t.1.1, t.1.2 i)), fun i ↦ hR A _ (t.2 i)⟩
      naturality A B f := by
        ext
        congrm ⟨($(u.naturality f) _, fun i ↦ $(v.naturality f) (_, _)), _⟩ }
  -- On points without witnesses `q 0` is `u`, which induces `α`.
  have h_deg_zero (A : C') (x : V'.obj A) :
      (α ≫ (restrictAlong c.functor).map (fromRel hU)).app A (relFreeAb.mk U' x) =
        (freeAbMap (q 0) ≫ (restrictAlong c.functor).map (π _)).app A
          (of ((noWitness R').inv A x)) := by
    refine (congrArg _ (hα A x)).trans
      (congrArg (fun t ↦ (π (boundary R 0)).app _ (FreeAbelianGroup.of t)) ?_)
    exact Subtype.ext (Prod.ext rfl (funext nofun))
  obtain ⟨z, hz, h_coc⟩ :=
    map_cocycleClass hU hU' (restrictAlong c.functor) c.coeffHom (fun m ↦ freeAbMap (q m))
      h_deg_zero
      (fun _ _ _ ↦ hom_ext) y
  -- The induced cocycle `z` is `y'`: they agree on generators by `hy`.
  obtain rfl : z = y' := (cancel_epi (π _)).1 (hz.trans (hom_ext hy))
  exact h_coc

end witnessed

end WitnessCocycles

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

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesRelFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

variable {K : AbFunctor C} (μ : abTensor F G ⟶ K) (x : H M F a) (y : H N G b)

/-- For x in Ext^a(M,F), y in Ext^b(N,G), M and G of flat values, the product in Ext^{a+b}(M ⊗
N, K): their external product pushed along μ: F ⊗ G → K. -/
def cup {n : ℕ} (h : b + a = n) : H ((abTensor.obj M).obj N) K n :=
  push ((abTensor.obj M).obj N) μ n
    ((y.mapExactFunctor (abTensor M)).comp (x.mapExactFunctor (abTensor.flip G)) h)

attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.comp_of
/-- The product `New.Variety.cup` is natural in both spaces. Here `H N F n` is `Ext^n(N, F)` for
functors from `C` to abelian groups, `⊗` is their pointwise tensor product `abTensor`, and `H.map`
is the pull-back of classes along a morphism. Let `x ∈ Ext^a(M, F)` and `y ∈ Ext^b(N, G)` with
`b + a = n`, let `μ : F ⊗ G ⟶ K`, and let `M`, `M'`, `G` have flat values. Let `α : M' ⟶ M` and
`β : N' ⟶ N`, and let `γ : L ⟶ M ⊗ N` be `γ' : L ⟶ M' ⊗ N'` followed by `α ⊗ β` (`h`). Then in
`Ext^n(L, K)` the pull-back along `γ` of the product of `x` and `y` is the pull-back along `γ'` of
the product of `α^* x` and `β^* y`. -/
lemma cup_map {M N N' F G : AbFunctor C} {a b n : ℕ} [HasFlatValues M] [HasFlatValues G]
    {K : AbFunctor C} (μ : (abTensor.obj F).obj G ⟶ K) (x : H M F a) (y : H N G b)
    {M' : AbFunctor C} [HasFlatValues M'] (hn : b + a = n) (α : M' ⟶ M) (β : N' ⟶ N)
    {L : AbFunctor C} {γ : L ⟶ (abTensor.obj M).obj N} {γ' : L ⟶ (abTensor.obj M').obj N'}
    (h : γ' ≫ (abTensor.map α).app N' ≫ (abTensor.obj M).map β = γ) :
    H.map K γ n (cup μ x y hn) =
      H.map K γ' n (cup μ (H.map F α a x) (H.map G β b y) hn) := by
  -- On the right `α` sits between the classes of `y` and `x`; naturality moves it past the class
  -- of `y` to the space, where `γ'`, `α` and `β` compose to `γ` by `h`.
  let z : H ((abTensor.obj M).obj G) K a :=
    push ((abTensor.obj M).obj G) μ a (x.mapExactFunctor (abTensor.flip.obj G))
  have h_nat :
      push ((abTensor.obj M').obj N) ((abTensor.map α).app G) b
          (y.mapExactFunctor (abTensor.obj M')) =
        H.map ((abTensor.obj M).obj G) ((abTensor.map α).app N) b
          (y.mapExactFunctor (abTensor.obj M)) :=
    mapExactFunctor_naturality (abTensor.map α) y
  calc H.map K γ n (cup μ x y hn)
      = H.map K (γ' ≫ (abTensor.obj M').map β) n
          ((H.map ((abTensor.obj M).obj G) ((abTensor.map α).app N) b
            (y.mapExactFunctor (abTensor.obj M))).comp z hn) := by
        simp [z, cup, H.push, H.map, Ext.comp_assoc, hn, h]
    _ = H.map K (γ' ≫ (abTensor.obj M').map β) n
          ((push ((abTensor.obj M').obj N) ((abTensor.map α).app G) b
            (y.mapExactFunctor (abTensor.obj M'))).comp z hn) := by
        rw [h_nat]
    _ = H.map K γ' n (cup μ (H.map F α a x) (H.map G β b y) hn) := by
        simp [z, cup, H.push, H.map, Ext.comp_assoc, hn, mapExactFunctor_comp, mapExactFunctor_mk₀]

variable {F' : AbFunctor C'} {c : Comparison F F'}

/-- Let y be the pull-back of a class x along a comparison c = (ψ, β) and A: N' → N∘ψ. Let φ be an
endofunctor of C', with s: F' → F'∘φ and α: N' → N'∘φ. If σ: ψ → ψ∘φ satisfies βφ∘Fσ = s∘β and
Aφ∘α = Nσ∘A, then restricting y along φ and pulling back along α gives the push-forward s_*y in
total Ext. -/
lemma TotalH.pull_twist {N : C ⥤ AddCommGrpCat} {N' : AbFunctor C'} {φ : C' ⥤ C'} {x : H N F n}
    {y : H N' F' n} {A : N' ⟶ c.functor ⋙ N} {s : F' ⟶ φ ⋙ F'} (h : y = c.pull A n x)
      (σ : c.functor ⟶ φ ⋙ c.functor)
    (α : N' ⟶ φ ⋙ N') (h_coeff : whiskerRight σ F ≫ φ.whiskerLeft c.coeffHom = c.coeffHom ≫ s)
    (h_space : α ≫ φ.whiskerLeft A = A ≫ whiskerRight σ N) :
    pullbackAlong α (map (restrictAlong φ) y.toTotalH) = comp y.toTotalH (homClass s) := by
  -- Both sides are pull-backs of `x`, and `σ` moves from the coefficients to the space.
  have h_move : Comparison.pull ⟨c.functor, whiskerRight σ F ≫ φ.whiskerLeft c.coeffHom⟩ A n x =
      Comparison.pull ⟨φ ⋙ c.functor, φ.whiskerLeft c.coeffHom⟩ (A ≫ whiskerRight σ N) n x := by
    rw [Comparison.pull_whiskerRight]
  simpa [h, h_space, ← h_coeff, map_def, Comparison.pull, H.map, H.push, mapExtAddHom,
    mapExactFunctor_comp, mapExactFunctor_mk₀, mapExactFunctor_mapExactFunctor] using! congrArg
    toTotalH h_move.symm

/-- Let `c` be a comparison from `F` on `C` to `F'` on `C'`, let `η : Θ' ⟶ c.functor ⋙ Θ` be a
natural transformation, and let `x ∈ H (Θ ⋙ N) F a` and `y ∈ H (Θ ⋙ N') F b` be Ext classes with
`b + a = n`. Suppose `c` carries the multiplication `μ : F ⊗ F ⟶ F` to `μ' : F' ⊗ F' ⟶ F'` (`hμ`),
and `F`, `F'`, `N` have flat values. Then pulling back the product `cup μ x y` along `c` and `η`
gives the `μ'`-product of the pull-backs of `x` and `y` along `c` and `η`. -/
lemma Comparison.pull_cup {F : AbFunctor C} {a b n : ℕ} {A : Type _} [Category A]
    {N N' : AbFunctor A} {Θ : C ⥤ A} {Θ' : C' ⥤ A} {F' : AbFunctor C'} {c : Comparison F F'}
    {η : Θ' ⟶ c.functor ⋙ Θ} [HasFlatValues F] [HasFlatValues F'] [HasFlatValues N]
    {μ : (abTensor.obj F).obj F ⟶ F} {μ' : (abTensor.obj F').obj F' ⟶ F'} (hμ :
      (abTensor.map c.coeffHom).app (c.functor ⋙ F) ≫ (abTensor.obj F').map c.coeffHom ≫ μ' =
        c.functor.whiskerLeft μ ≫ c.coeffHom)
    (x : H (Θ ⋙ N) F a) (y : H (Θ ⋙ N') F b) (h : b + a = n) :
    c.pull (whiskerRight η ((abTensor.obj N).obj N')) n (cup μ x y h :) =
      cup μ' (c.pull (whiskerRight η N) a x) (c.pull (whiskerRight η N') b y) h := by
  -- A pull-back is restriction along `c.functor` and push along `c.coeffHom`, then pull-back along
  -- `η`; the product commutes with each of the two steps.
  let x' : H (c.functor ⋙ Θ ⋙ N) F' a := push _ c.coeffHom a
    (x.mapExactFunctor (restrictAlong c.functor))
  let y' : H (c.functor ⋙ Θ ⋙ N') F' b :=
    push _ c.coeffHom b (y.mapExactFunctor (restrictAlong c.functor))
  -- First step: `mapExactFunctor_naturality` moves the push of `y` along `c.coeffHom` past the
  -- class of `x`; there the two pushes and the pairing `μ'` compose as `hμ` says.
  have h_push :
      push _ c.coeffHom n ((cup μ x y h).mapExactFunctor (restrictAlong c.functor)) = cup μ' x' y'
        h := by
    have h_nat := congrArg (push _ ((abTensor.map c.coeffHom).app F' ≫ μ') a)
      (mapExactFunctor_naturality (abTensor.flip.map c.coeffHom)
        (x.mapExactFunctor (restrictAlong c.functor)))
    -- Simplify `h_nat` in place: stated in simplified form it would need the degree equations
    -- written out.
    simp [hμ, H.push, mapExactFunctor_mapExactFunctor, H.map] at h_nat
    simp [x', y', cup, ← h_nat, H.push, mapExactFunctor_comp, mapExactFunctor_mapExactFunctor,
      mapExactFunctor_mk₀]
    rfl -- restricting along `c.functor` commutes with `⊗` by definition
  -- Second step: `η` on a tensor product is `η` on each factor, so `cup_map` applies.
  have h_eta : 𝟙 _ ≫ (abTensor.map (whiskerRight η N)).app (Θ' ⋙ N') ≫
      (abTensor.obj _).map (whiskerRight η N') = whiskerRight η ((abTensor.obj N).obj N') :=
    abTensor_hom_ext fun _ _ _ ↦ rfl
  have h_map : H.map F' (whiskerRight η ((abTensor.obj N).obj N')) n (cup μ' x' y' h) =
      cup μ' (H.map F' (whiskerRight η N) a x') (H.map F' (whiskerRight η N') b y') h :=
    (cup_map μ' x' y' h _ _ h_eta).trans (map_id _)
  exact (congrArg (H.map F' _ n) h_push).trans h_map

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.NoetherNormalization
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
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

/-- If `χ` kills the kernel of `φ` and `φ ∘ v` lies on the cone of `g`, then so does `χ ∘ v`. -/
lemma IsHomogeneousSolution.of_ker {D : Type} [CommRing D] [Algebra k D] (χ : A →ₐ[k] D)
    (h_ker : ∀ r : A, φ r = 0 → χ r = 0) (h_sol : IsHomogeneousSolution k g (φ ∘ v)) :
    IsHomogeneousSolution k g (χ ∘ v) := by
  intro n F hF h_g
  -- `F (χ ∘ v) = χ (F v)`, and `φ (F v) = F (φ ∘ v) = 0`
  have h_φ : φ (aeval v F) = 0 := by
    rw [comp_aeval_apply v φ F]
    exact h_sol hF h_g
  have h_χ : χ (aeval v F) = 0 := h_ker _ h_φ
  rw [comp_aeval_apply v χ F] at h_χ
  exact h_χ

lemma IsHomogeneousSolution.map : IsHomogeneousSolution k g v → IsHomogeneousSolution k g (φ ∘ v) :=
  of_ker 1 φ (by simp)

lemma IsHomogeneousSolution.smul (u : C) (h : IsHomogeneousSolution k g v) :
    IsHomogeneousSolution k g (u • φ ∘ v) := by
  intro n F hF h_g
  have h_map : aeval (φ ∘ v) F = 0 := h.map φ hF h_g
  rw [aeval_smul_of_isHomogeneous hF, h_map, mul_zero]

/-- If `t` is transcendental over the ring `B` of the entries of `g`, every polynomial that
vanishes at `t • g`, homogeneous or not, vanishes at each point `v` of the cone of `g`. -/
lemma IsHomogeneousSolution.aeval_eq_zero_of_transcendental [Algebra B L] [IsScalarTower k B L]
    {t : L} (ht : Transcendental B t) (h_sol : IsHomogeneousSolution k g v)
    (h_zero : aeval (t • algebraMap B L ∘ g) F = 0) :
    aeval v F = 0 := by
  -- Split `F` into homogeneous components `F_n`. The values `F_n(g)` are the coefficients of a
  -- polynomial over `B` that vanishes at `t`, so they are zero.
  let P : Polynomial B :=
    ∑ n ∈ range (F.totalDegree + 1), .monomial n (aeval g (homogeneousComponent n F))
  rw [← F.sum_homogeneousComponent, map_sum] at h_zero ⊢
  -- `P (t)` is the sum in `h_zero`, by homogeneity of the `F_n`
  have h_sum : P.aeval t = ∑ n ∈ range (F.totalDegree + 1),
      aeval (t • algebraMap B L ∘ g) (homogeneousComponent n F) := by
    simp [P, Polynomial.aeval_monomial, mul_comm, aeval_algebraMap_apply,
      aeval_smul_of_isHomogeneous (homogeneousComponent_mem _ F)]
  have hP : P = 0 := transcendental_iff.mp ht P (h_sum.trans h_zero)
  refine sum_eq_zero fun n hn ↦ h_sol (homogeneousComponent_mem n F) ?_
  -- the value `F_n(g)` is the `n`-th coefficient of `P = 0`
  simpa [P, Polynomial.coeff_monomial, hn] using congrArg (Polynomial.coeff · n) hP

/-- An element of a field `L` that lies in every valuation ring containing the image of `f` is
integral over that image. -/
lemma isIntegralElem_of_valuationSubring {f : A →+* L} {x : L}
    (h : ∀ V : ValuationSubring L, (∀ a : A, f a ∈ V) → x ∈ V) :
    f.IsIntegralElem x := by
  -- The integral closure of `A` in `L` is the intersection of the valuation rings that contain it.
  let algebraL : Algebra A L := f.toAlgebra
  refine (integralClosure A L).toSubring.eq_iInf_of_isIntegrallyClosedIn.ge ?_
  simpa using fun V hV ↦ h V fun a ↦ hV isIntegral_algebraMap

/-! ### Noether normalisation -/

/-- Λ is a Noether normalisation of g: the Λ_0, …, Λ_d are linear forms, the values Λ_j(g) have no
non-zero homogeneous relation, and every field-valued point v of the cone of g is integral over
any image of a `k`-algebra that contains the values Λ_j(v). -/
def IsNoetherNormalization (g : ι → L) : Prop :=
  -- the values of the forms `Λ j` at `g` satisfy no non-zero homogeneous relation over `k`
  IsHomogeneousSolution k (evalForms Λ g) (X (R := k)) ∧
  -- a solution `v` of the homogeneous equations of `g` is integral over every ring `R` whose
  -- image contains the values of `Λ` at `v`
  ∀ {K R : Type} [Field K] [Algebra k K] [CommRing R] [Algebra k R] (φ : R →ₐ[k] K)
      (p : Fin (d + 1) → R) (v : ι → K),
    IsHomogeneousSolution k g v → evalForms Λ v = φ ∘ p → ∀ i : ι,
    φ.IsIntegralElem (v i)

/-- Let `φ : A → C` be integral and `ψ : A → L` a map to an algebraically closed field whose
kernel contains that of `φ`. Then `ψ = χ ∘ φ` for some map `χ : C → L` of `k`-algebras. -/
lemma exists_algHom_comp_eq_of_integral [IsAlgClosed L] (hφ_int : φ.IsIntegral)
    (h_ker : ker φ ≤ ker ψ) :
    ∃ χ : C →ₐ[k] L, χ.comp φ = ψ := by
  -- Take a prime `q` of `C` over the kernel of `ψ`. Then `C ⧸ q` is an algebraic extension of the
  -- domain `A ⧸ ker ψ`, whose embedding in `L` extends.
  algebraize [φ.toRingHom, (kerLiftAlg ψ).toRingHom]
  have h_prime : (ker ψ).IsPrime := ker_isPrime ψ
  obtain ⟨q, -, hq_prime, hq⟩ :
      ∃ q ≥ (⊥ : Ideal C), q.IsPrime ∧ q.comap (algebraMap A C) = ker ψ :=
    exists_ideal_over_prime_of_isIntegral (ker ψ) (⊥ : Ideal C) h_ker
  have : q.LiesOver (ker ψ) := ⟨hq.symm⟩
  have h_alg : Algebra.IsAlgebraic (A ⧸ ker ψ) (C ⧸ q) :=
    (Algebra.IsIntegral.tower_top A).isAlgebraic
  have : Module.IsTorsionFree (A ⧸ ker ψ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (kerLiftAlg_injective ψ)
  have : Module.IsTorsionFree (A ⧸ ker ψ) (C ⧸ q) :=
    FaithfulSMul.to_isTorsionFree (A ⧸ ker ψ) (C ⧸ q)
  let χ : C ⧸ q →ₐ[A ⧸ ker ψ] L := IsAlgClosed.lift
  exact ⟨(χ.restrictScalars k).comp (toAlgHom k C _), AlgHom.ext fun a ↦ χ.commutes ⟦a⟧⟩

variable {Λ} {g : ι → L}

open _root_.IsIntegralClosure _root_.Ideal.IsIntegralClosure _root_.FiniteGaloisIntermediateField in
/-- Finitely many elements of an algebraically closed field, integral over a noetherian normal
domain `A` of characteristic zero, lie in a finite `A`-algebra `B` whose ring of invariants is
`A`. -/
lemma exists_galois_hull [Finite ι]
    [IsDomain A] [IsNoetherianRing A] [CharZero A] [IsIntegrallyClosed A]
    [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] (hg : ∀ i : ι, IsIntegral A (g i)) :
    ∃ᵉ (B : CommAlgCat.{0} A) (_ : Fintype Gal(B/A)) (j : B →ₐ[A] L) (x : ι → B),
      Algebra.IsInvariant A B Gal(B/A) ∧ (algebraMap A B).Finite ∧ Injective j ∧ j ∘ x = g := by
  -- `B` is the integral closure of `A` in a finite Galois extension `N` of `Frac A` in `L` that
  -- contains the `g i`.
  let K : Type := FractionRing A
  let algebraKL : Algebra K L := FractionRing.liftAlgebra A L
  let g' (i : ι) : algebraicClosure K L := ⟨g i, (hg i).tower_top⟩
  let N : IntermediateField K (algebraicClosure K L) :=
    (FiniteGaloisIntermediateField.adjoin K (.range g')).toIntermediateField
  let B : Subalgebra A N := integralClosure A N
  have h_frac : IsFractionRing B N := isFractionRing_of_finite_extension A K N B
  let x (i : ι) : B :=
    ⟨⟨g' i, subset_adjoin K _ ⟨i, rfl⟩⟩, .of_map (algebraMap_injective N L) (hg i)⟩
  let j : B →ₐ[A] L := ⟨algebraMap B L, fun _ ↦ rfl⟩
  exact ⟨.of A B, .ofEquiv _ (galRestrict A K N B).toEquiv, j, x, isInvariant_of_isGalois' A K N B,
    finite_algebraMap.mpr (finite A K N B), algebraMap_injective B L, rfl⟩

/-- Elimination step of Noether normalisation. If the values of the linear forms `Λ` at `g` satisfy
a homogeneous relation `f`, and `a` is a point with `f a ≠ 0` and `a 0 ≠ 0`, then on the cone of `g`
a common zero with entries in a field `K` of the forms `Λ (j + 1) - (a (j + 1) / a 0) • Λ 0` is a
common zero of `Λ`. -/
lemma aeval_eq_zero_of_eliminated_forms {m : ℕ} {f : MvPolynomial (Fin (d + 1)) k}
    (hf : f.IsHomogeneous m) (h_rel : aeval (evalForms Λ g) f = 0) {a : Fin (d + 1) → k}
    (hfa : MvPolynomial.eval a f ≠ 0) (ha₀ : a 0 ≠ 0) {K : Type} [Field K] [Algebra k K] {x : ι → K}
    (hx : IsHomogeneousSolution k g x)
    (h_zero : ∀ j : Fin d, (Λ j.succ - (a j.succ / a 0) • Λ 0).val.aeval x = 0) (j : Fin (d + 1)) :
    (Λ j).val.aeval x = 0 := by
  -- the relation is a homogeneous equation of `g`, so it holds at `x`
  have h_relx : aeval (evalForms Λ x) f = 0 := by
    simpa [aeval_bind₁, h_rel] using hx (hf.aeval _ fun j ↦ (Λ j).prop)
  -- the values of `Λ` at `x` are proportional to `a`
  obtain ⟨c, h_prop⟩ : ∃ c : K, evalForms Λ x = c • algebraMap k K ∘ a := by
    refine ⟨(a 0)⁻¹ • evalForms Λ x 0, funext (forall_fin_succ.mpr ?_)⟩
    simpa [ha₀, algebraMap_eq_smul_one, smul_smul, div_eq_mul_inv, sub_eq_zero] using h_zero
  -- by homogeneity `c ^ m * f a = 0`, so `c = 0`
  have h_pow : c ^ m * algebraMap k K (MvPolynomial.eval a f) = 0 := by
    simpa [h_prop, aeval_smul_of_isHomogeneous hf, aeval_algebraMap_apply] using h_relx
  have hc : c = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h_pow).resolve_right (by simpa using hfa))
  simpa [hc] using congrFun h_prop j

/-- If linear forms `Λ` have no non-trivial common zero on the cone of a finite tuple `g` over any
field, then a point `v` of the cone with `Λ v = φ ∘ p` has coordinates integral over the image of
`φ`. -/
lemma isIntegralElem_of_no_common_zero [Finite ι]
    (h_no_common_zero : ∀ {K : Type} [Field K] [Algebra k K] (v : ι → K),
      IsHomogeneousSolution k g v →
      (∀ j : Fin (d + 1), (Λ j).val.aeval v = (0 : K)) → v = 0)
    {K R : Type} [Field K] [Algebra k K] [CommRing R] [Algebra k R] (φ : R →ₐ[k] K)
    (p : Fin (d + 1) → R) (v : ι → K) (hv : IsHomogeneousSolution k g v)
    (h_val : evalForms Λ v = φ ∘ p) (i : ι) :
    φ.IsIntegralElem (v i) := by
  -- Show `v i ∈ V` for each valuation ring `V` that contains the image of `φ`. Divide `v` by a
  -- coordinate `v j` of largest valuation. If `v j ∉ V`, the quotient reduces to a common zero
  -- of `Λ` over the residue field whose `j`-th coordinate is `1`, against `h_no_common_zero`.
  refine isIntegralElem_of_valuationSubring fun V hV ↦ ?_
  -- largest valuation says that each `v l` is a multiple of `v j` by some `x l ∈ V`
  have h_nonempty : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ : ∃ j : ι, ∀ l : ι, ∃ x : V, x • v j = v l := exists_max (V.valuation ∘ v)
  choose x hx using hj
  algebraize [(φ.toRingHom.codRestrict V hV).comp (algebraMap k _)]
  let incl : V →ₐ[k] K := AlgHom.mk V.subtype φ.commutes'
  suffices h_vj_le : V.valuation (v j) ≤ 1 by
    rw [← hx i]
    exact mul_mem (x i).prop ((V.valuation_le_one_iff _).mp h_vj_le)
  by_contra! h_big
  have hvj : v j ≠ 0 := ne_zero_of_map h_big.ne_zero
  have h_quot : incl ∘ x = (v j)⁻¹ • v :=
    (eq_inv_smul_iff₀ hvj).mpr <| funext fun l ↦ (mul_comm _ _).trans (hx l)
  let red : V →ₐ[k] IsLocalRing.ResidueField V :=
    IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V)
  have h_res {y : V} : red y = 0 ↔ V.valuation y < 1 := by simp [red, V.valuation_lt_one_iff]
  -- the reduction of `x` lies on the cone, since `incl ∘ x` is a multiple of `v`
  have h_ker (r : V) (hr : incl r = 0) : red r = 0 := by
    rw [show r = 0 from Subtype.ext hr, map_zero]
  have h_incl : IsHomogeneousSolution k g (incl ∘ x) := by
    rw [h_quot]
    exact hv.smul (AlgHom.id k K) (v j)⁻¹
  have h_cone : IsHomogeneousSolution k g (red ∘ x) := .of_ker incl red h_ker h_incl
  -- `Λ l x = (v j)⁻¹ * φ (p l)` has valuation less than one
  have h_zero (l : Fin (d + 1)) : (Λ l).val.aeval (red ∘ x) = 0 := by
    have h_incl_l : (((Λ l).val.aeval x : V) : K) = (v j)⁻¹ * φ (p l) := by
      calc (((Λ l).val.aeval x : V) : K) = evalForms Λ (incl ∘ x) l :=
            comp_aeval_apply x incl (Λ l).val
        _ = ((v j)⁻¹ • evalForms Λ v) l := by rw [h_quot, evalForms_smul]
        _ = (v j)⁻¹ * φ (p l) := by simp [h_val]
    have h_le : V.valuation (φ (p l)) ≤ 1 := V.valuation_le_one ⟨φ (p l), hV (p l)⟩
    have h_lt_one : V.valuation ((v j)⁻¹ * φ (p l)) < 1 := by
      simpa [inv_mul_lt_one₀ h_big.pos] using h_le.trans_lt h_big
    -- `Λ l (red ∘ x) = red (Λ l x)`
    refine (comp_aeval_apply x red (Λ l).val).symm.trans ?_
    rw [h_res, h_incl_l]
    exact h_lt_one
  have h_lt : V.valuation (x j) < 1 := h_res.mp (congrFun (h_no_common_zero _ h_cone h_zero) j)
  -- but `x j = (v j)⁻¹ * v j = 1`
  have h_xj : ((x j : V) : K) = 1 := (congrFun h_quot j).trans (inv_mul_cancel₀ hvj)
  simp [h_xj] at h_lt

/-- Let `A` be the ring of invariants of the finite group of `A`-automorphisms of `B`. Two maps
of `k`-algebras from `B` to a field (`k` of characteristic zero) that agree on `A` differ by such an
automorphism. -/
lemma exists_algEquiv_of_comp_eq [CharZero k] [Algebra A B] [IsScalarTower k A B] [Fintype Gal(B/A)]
    (hinv : Algebra.IsInvariant A B Gal(B/A)) {χ ψ : B →ₐ[k] L}
    (h_agree : χ.comp (toAlgHom k A B) = ψ.comp (toAlgHom k A B)) :
    ∃ τ : Gal(B/A), ∀ a : B, ψ a = χ (τ a) := by
  -- A vector space over the infinite field `k` is not a finite union of proper subspaces, so it
  -- is enough to find, for each `a`, some `τ` with `ψ a = χ (τ a)`.
  suffices hcover : ∀ a : B, ∃ τ : Gal(B/A), ψ a = χ (τ a) by
    have h_mem (a : B) :
        a ∈ ⋃ τ : Gal(B/A), ((ψ.equalizer (χ.comp (τ.restrictScalars k))).toSubmodule : Set B) := by
      simpa using hcover a
    simpa [Submodule.eq_top_iff'] using Subspace.exists_eq_top_of_iUnion_eq_univ
      (p := fun τ : Gal(B/A) ↦ (ψ.equalizer (χ.comp (τ.restrictScalars k))).toSubmodule)
      (Set.eq_univ_of_forall h_mem)
  intro a
  -- The polynomial `∏ τ, (X - τ a)` comes from some `P` over `A`.
  obtain ⟨P, hP : P.map (algebraMap A B) = MulSemiringAction.charpoly Gal(B/A) a⟩ :
    MulSemiringAction.charpoly (B ≃ₐ[A] B) a ∈ Polynomial.lifts (algebraMap A B) :=
    hinv.charpoly_mem_lifts (b := a)
  have hroot (θ : B →ₐ[k] L) :
      P.eval₂ (θ.comp (toAlgHom k A B)).toRingHom (ψ a) = 0 ↔ ∃ τ : Gal(B/A), ψ a = θ (τ a) := by
    rw [show (θ.comp (toAlgHom k A B)).toRingHom = θ.toRingHom.comp (algebraMap A B) from rfl,
      ← P.eval₂_map, hP, MulSemiringAction.charpoly_eq, Polynomial.eval₂_finsetProd,
      prod_eq_zero_iff]
    simp [sub_eq_zero]
  -- `ψ a` is a root of the image of `P` under `ψ`, which is also its image under `χ`.
  rw [← hroot χ, h_agree, hroot ψ]
  exact ⟨1, rfl⟩

/-- Let `f : k[X₀, …, X_d] → B` be finite and `b` a family of tuples over `B` such that `Λ` takes
the tuple `b σ₀` to `f ∘ X`. Then `aeval b` is integral: composed with the substitution of the
forms `Λ` in the variables `(σ₀, i)`, it is `f`. -/
lemma isIntegral_aeval_of_evalForms_eq {G B : Type} [CommRing B] [Algebra k B]
    (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B) (hf_fin : f.toRingHom.Finite) (b : G → ι → B)
    (σ₀ : G) (hΛb : evalForms Λ (b σ₀) = f ∘ X) :
    (aeval (R := k) ↿b).IsIntegral := by
  let θ : MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (G × ι) k :=
    bind₁ fun l ↦ rename (Prod.mk σ₀) (Λ l).val
  have hfactor : (aeval (R := k) ↿b).comp θ = f := by
    refine algHom_ext fun l ↦ ?_
    simp only [θ, AlgHom.comp_apply, bind₁_X_right, aeval_rename]
    exact congrFun hΛb l
  refine .tower_top θ.toRingHom _ ?_
  show ((aeval (R := k) ↿b).comp θ).toRingHom.IsIntegral
  rw [hfactor]
  exact hf_fin.to_isIntegral

variable [CharZero k] [Finite ι]

/-- The Galois closure of a Noether normalisation `Λ` of a finite tuple `g`: a finite group `G`, a
finite injective map `f : k[X₀, …, X_d] → B` of `k`-algebras and tuples `b σ` over `B`, `σ ∈ G`, on
the cone of `g`, that `Λ` takes to the variables and that `G` permutes up to proportionality. -/
structure IsNoetherNormalization.GaloisClosure (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (g : ι → L) where
  /-- The finite group that permutes the tuples `b σ`. -/
  G : GrpCat.{0}
  /-- The algebra over `k[X₀, …, X_d]` in which the tuples lie. -/
  B : CommAlgCat k
  /-- The group `G` is finite. -/
  fintype : Fintype G
  /-- The map from `k[X₀, …, X_d]`. -/
  f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B
  /-- The tuples, indexed by `G`. -/
  b : G → ι → B
  /-- Each `b σ` lies on the cone of `g`. -/
  isHomogeneousSolution (σ : G) : IsHomogeneousSolution k g (b σ)
  /-- The forms `Λ` take each `b σ` to the variables: `Λ j (b σ) = f (X j)`. -/
  evalForms_eq (σ : G) : evalForms Λ (b σ) = f ∘ X
  /-- The map `f` is finite. -/
  finite : f.toRingHom.Finite
  /-- The map `f` is injective. -/
  injective : Injective f
  /-- If `φ`, `ψ` map `B` to an algebraically closed field and `ψ (f (X j)) = u φ (f (X j))` for
  all `j`, then for some `τ ∈ G`, `ψ (b σ) = u φ (b (τ σ))` for all `σ`. -/
  exists_shift {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K) :
    u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ : G, ∀ σ : G, ψ ∘ b σ = u • φ ∘ b (τ * σ)

end New.Variety.CutsOutLocus

end NoetherNormalization

/-!
## Homogeneous coordinates of points of an embedded variety

Points of a scheme Y over Spec R with values in k-algebras A (`New.Variety.PointsIn`) are described
by homogeneous coordinates for a line bundle L that embeds Y (`New.LineBundle.IsProjEmbedding`,
finite index set ι).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GeometricPoints
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsAbelianSchemeObjOverSchemePullback _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.tangentCoords_zero _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Geometric points, specialisation, separating products and integral abelian varieties

Let `k` be an algebraically closed field. For schemes and morphisms locally of finite type, points
with values in `k` detect nonempty locally closed sets and images of morphisms, and this is used to
spread properties over commutative group schemes.
Smooth morphisms are shown to be geometrically reduced, and abelian schemes over `k` are shown to be
integral. The file also records that flat morphisms are injective on stalks. Finally it gives
criteria for families of complex points to be separating over a stalk of the base and on a product
of flat schemes.

## Main definitions and results

* `New.exists_section_mem`, `New.exists_point_mem`: a nonempty locally closed set in a scheme
  locally of finite type over `k` contains a `k`-point.
* `New.IsDenseFamily.of_fibres`: if the complex points `η i` are dense in `S` and `A` is smooth over
  `S`, a family containing every complex point of `A` over the `η i` is dense in `A`.
* `New.AddObj.property_of_isOpenImmersion`: take a commutative group scheme (`New.AddObj`) locally
  of finite type over `k`. A property induced by a property of ring maps spreads from a nonempty
  open part to the whole scheme, by translation.
* `New.AddObj.smoothOfRelativeDimension_of_fibres`: the relative dimension of an abelian scheme can
  be read off the fibres through a dense family of points.
* `New.isSeparatingFamily_stalk`: for `A` and `S` reduced and dense points of `A` with finitely many
  images in `S`, the lifts of those that factor through a stalk of `S` separate the base change of
  `A` to that stalk.
* `New.IsSeparatingFamily.prod`: separating points of `B`, paired with dense points of the fibres of
  `A` over their images in `S`, separate `A ×_S B`, for `A`, `B` flat and locally of finite type,
  `A` reduced, and `S` reduced, locally noetherian, with finitely many dense complex points.

Notions from other files:
* `New.IsDenseFamily`: the images of a family of complex points are dense.
* `New.IsSeparatingFamily`: the family is dense and the scheme is reduced.
* `New.IsAbelianScheme`: a smooth proper commutative group scheme on which multiplication by every
  `m ≠ 0` is surjective.
* `New.translation`: translation x ↦ x + z by a section z of a commutative group scheme.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

/-! ## Points over algebraically closed fields -/

/-!
## Geometric reducedness of smooth morphisms and integral abelian varieties

Two instances. A smooth morphism of schemes is geometrically reduced (locally it is étale over a
polynomial ring, `New.Variety.isReduced_of_algebra_etale`). An abelian scheme over an algebraically
closed field is integral. Here `New.IsAbelianScheme` asks a commutative group scheme to be smooth,
proper and divisible (multiplication by each `m ≠ 0` is onto); divisibility takes the place of the
usual connectedness of the fibres, and the second instance recovers it.
-/

section AbelianIntegral

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Algebra _root_.CategoryTheory.Algebra _root_.CategoryTheory.MorphismProperty _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Set _root_.AlgebraicGeometry.LocallyOfFiniteType

namespace New.Variety

/-- An abelian scheme (`New.IsAbelianScheme`: smooth, proper and divisible) over an algebraically
closed field is integral. -/
instance instIsIntegralLeftSchemeOfIsAlgClosedOfIsAbelianScheme {k : Type} [Field k] [IsAlgClosed k] (A : Over (Spec ⟨k⟩)) [hA : IsAbelianScheme A] :
    AlgebraicGeometry.IsIntegral A.left := by
  -- The `k`-points act by translation on the finite set of irreducible components, so `n • x` fixes
  -- every component, where `n = G.index` is the index of the kernel. As multiplication by `n` is
  -- onto, the component of the origin is everything.
  have : IsReduced A.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom
  have : IsNoetherian A.left :=
    { isLocallyNoetherian A.hom, compactSpace_of_universallyClosed A.hom with }
  have := (finite_irreducibleComponents_of_isNoetherian (X := A.left)).to_subtype
  -- Translation by a `k`-point is a homeomorphism, so it acts on the irreducible components.
  let P : Type := MonoidalCategoryStruct.tensorUnit (Over (Spec ⟨k⟩)) ⟶ A
  let act : AddAction P (irreducibleComponents A.left) :=
    { vadd g C := ⟨(translation g).left ⁻¹' C, preimage_mem_irreducibleComponents C.prop
        (translation g).left.isOpenEmbedding (by simp [C.prop.1.nonempty])⟩
      zero_vadd := by simp [HVAdd.hVAdd, preimage]
      add_vadd := by simp [P, HVAdd.hVAdd, preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left,
        add_assoc, comp_add] }
  let G : AddSubgroup P := (AddAction.toPermHom P (irreducibleComponents A.left)).ker
  let pt : Spec ⟨k⟩ := default
  let C : irreducibleComponents A.left :=
    ⟨irreducibleComponent ((0 : P).left pt), irreducibleComponent_mem_irreducibleComponents _⟩
  have h_univ : C.val = univ := by
    by_contra h_ne
    -- Otherwise some `k`-point `x` has `n • x` outside `C`.
    have h_onto : Surjective (G.index • 𝟙 A).left := hA.nsmul_surjective _ G.index_ne_zero_of_finite
    obtain ⟨x, hx⟩ : ∃ x : P, x.left pt ∈ (G.index • 𝟙 A).left ⁻¹' C.valᶜ := exists_point_mem A
      (isClosed_irreducibleComponent.isOpen_compl.preimage (by fun_prop)).isLocallyClosed
      ((nonempty_compl.mpr h_ne).preimage h_onto.surj)
    -- But `n • x` is the translate of the origin by `n • x`, which preserves `C`.
    have h_ker : AddAction.toPermHom P _ (G.index • x) = 0 := G.nsmul_index_mem x
    have h_fix : (translation (G.index • x)).left ⁻¹' C.val = C.val :=
      congrArg Subtype.val (DFunLike.congr_fun (congrArg Additive.toMul h_ker) C)
    have h_mem : ((0 : P) ≫ translation (G.index • x)).left pt ∈ C.val :=
      h_fix.symm.subset mem_irreducibleComponent
    have h_transl : (0 : P) ≫ translation (G.index • x) = x ≫ (G.index • 𝟙 A) := by
      simp [comp_add, comp_nsmul]
    exact hx (by rwa [h_transl] at h_mem)
  have : IrreducibleSpace A.left :=
    (irreducibleSpace_def _).mpr (h_univ.subst isIrreducible_irreducibleComponent)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end New.Variety

end AbelianIntegral

/-!
## Specialisation to geometric points and flat morphisms on stalks

`New.Variety.AllSpecializeTo S Q` says that every point of `S` specialises to a geometric point with
the property `Q`.
-/

section Specialisation

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.RingHom.FaithfullyFlat _root_.AlgebraicGeometry.Flat

/-- Every point of `S` specialises to the image of the closed point under some `t : Spec k ⟶ S` with
`k` algebraically closed and `Q t`. -/
def New.Variety.AllSpecializeTo (S : Scheme)
    (Q : ∀ {k : Type} [Field k], (Spec ⟨k⟩ ⟶ S) → Prop) : Prop :=
  ∀ s : S, ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (t : Spec ⟨k⟩ ⟶ S),
    s ⤳ t (IsLocalRing.closedPoint k) ∧ Q t

end Specialisation

/-!
## Separating families of points over a stalk and on products of flat schemes

A family of complex points of a scheme is separating (`New.IsSeparatingFamily`) if the scheme is
reduced and the points are dense (`New.IsDenseFamily`); regular functions are then determined by
their values there.
-/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.pullback _root_.Set _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.Pullback _root_.AlgebraicGeometry.Scheme.Pullback _root_.CategoryTheory.Over _root_.GRHReadable.New.PointFn _root_.Filter

/-- Let `S` and `A` be reduced, `z : A ⟶ S`, `s` a point of `S`, and `x w` complex points of `A`
with dense images and with finitely many composites `x w ≫ z`. Consider the pairs of an index `w`
and a map `ψ` from the stalk `𝒪_{S,s}` to `ℂ` such that `x w ≫ z` factors through `Spec 𝒪_{S,s}`
via `Spec.map ψ`. The points `(x w, Spec.map ψ)` of `A ×_S Spec 𝒪_{S,s}` form a separating family:
this scheme is reduced and the images of these points are dense. -/
lemma isSeparatingFamily_stalk {S : Scheme} [IsReduced S] {W : Type} {A : Scheme} {z : A ⟶ S}
    {x : W → (Spec (.of ℂ) ⟶ A)} [IsReduced A] (h_dense : IsDenseFamily x)
    (h_finite : (range fun w : W ↦ x w ≫ z).Finite) (s : S) :
    IsSeparatingFamily
      (Z := Σ' (w : W) (ψ : S.presheaf.stalk s ⟶ .of ℂ), Spec.map ψ ≫ S.fromSpecStalk s = x w ≫ z)
      fun ⟨w, ψ, h_factor⟩ ↦ (pullback.lift (x w) (Spec.map ψ) h_factor.symm :
        Spec (.of ℂ) ⟶ pullback z (S.fromSpecStalk s)) := by
  let P : Scheme := pullback z (S.fromSpecStalk s)
  let π : P ⟶ A := fst z (S.fromSpecStalk s)
  refine ⟨?_, π.isEmbedding.dense_iff.2 fun y ↦ ?_⟩
  · -- The stalk maps of `π` are bijective, and the stalks of `A` are reduced.
    suffices ∀ y : P, _root_.IsReduced (P.presheaf.stalk y) from isReduced_of_isReduced_stalk P
    intro y
    let e : A.presheaf.stalk (π y) ≃+* P.presheaf.stalk y := .ofBijective (π.stalkMap y).hom
      ⟨stalkMap_injective_of_flat π y, π.stalkMap_surjective y⟩
    exact isReduced_of_injective e.symm e.symm.injective
  -- Of the finitely many images in `S`, only those that specialise to `s` lie near `s`, and so
  -- near `z (π y)`, which specialises to `s`.
  let c : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  let C : Set S := range fun w : W ↦ (x w ≫ z) c
  have hC : C.Finite := (h_finite.image fun p ↦ p c).subset (by simp [C, ← range_comp'])
  have h_spec : z (π y) ⤳ s := by
    simpa [range_fromSpecStalk] using (range_fst z (S.fromSpecStalk s)).subset (mem_range_self y)
  have h_near : ∀ᶠ a in nhds (π y), z a ∈ C → z a ⤳ s := (z.continuous.tendsto (π y)).eventually
    ((eventually_specializes_of_finite hC s).filter_mono (specializes_iff_nhds.1 h_spec))
  -- So the `x w` whose image specialises to `s` accumulate at `π y`, and these lift.
  refine (((mem_closure_iff_frequently.1 (h_dense (π y))).and_eventually h_near).mono
    ?_).mem_closure
  rintro _ ⟨⟨w, rfl⟩, hw⟩
  have hw_spec : (x w ≫ z) c ⤳ s := hw ⟨w, rfl⟩
  let ψ : S.presheaf.stalk s ⟶ .of ℂ :=
    S.presheaf.stalkSpecializes hw_spec ≫ stalkClosedPointTo (x w ≫ z)
  have hψ : Spec.map ψ ≫ S.fromSpecStalk s = x w ≫ z := by
    rw [Spec.map_comp, Category.assoc, SpecMap_stalkSpecializes_fromSpecStalk]
    exact Spec_stalkClosedPointTo_fromSpecStalk _
  exact ⟨pullback.lift (x w) (Spec.map ψ) hψ.symm c, ⟨⟨w, ψ, hψ⟩, rfl⟩,
    by rw [← Hom.comp_apply, pullback.lift_fst]⟩

/-- Let `S` be reduced with finitely many complex points `ξ i` whose images are dense. An element
`a` of the stalk at `x` is zero if `ψ a = 0` for every map `ψ` from the stalk to `ℂ` such that
some `ξ i` factors through the spectrum of the stalk via `Spec.map ψ`. -/
lemma stalk_eq_zero_of_forall_factor {S : Scheme} [IsReduced S] {J : Type} [Finite J]
    {ξ : J → (Spec (.of ℂ) ⟶ S)} (hξ : IsDenseFamily ξ) {x : S} (a : S.presheaf.stalk x)
    (h_vanish : ∀ (i : J) (ψ : S.presheaf.stalk x ⟶ .of ℂ),
      Spec.map ψ ≫ S.fromSpecStalk x = ξ i → ψ a = 0) :
    a = 0 := by
  -- View `a` as a regular function `f` on the ring-valued points (`PointFn`) of
  -- `S ×_S Spec 𝒪_{S,x}`, where the lifts of the `ξ i` separate. It agrees at these lifts with the
  -- function of the zero section, hence also at the tautological point `inv q`, where it is `a`.
  let q : pullback (𝟙 S) (S.fromSpecStalk x) ⟶ Spec (S.presheaf.stalk x) := snd _ _
  let f : PointFn (pullback (𝟙 S) (S.fromSpecStalk x)) := fun _ y ↦ preimage (y ≫ q) a
  have hf : IsRegularOn f ⊤ := by simp [f, IsRegularOn]
  have h_eq : f _ (inv q) = ofSection (U := ⊤) 0 _ (inv q) := by
    refine (isSeparatingFamily_stalk (z := 𝟙 S) hξ (toFinite _) x).pointFn_ext hf
      (isRegularOn_ofSection 0) (fun ⟨i, ψ, hψ⟩ _ ↦ ?_) _ (inv q) landsIn_top
    -- At the lift given by `ψ` the function `f` takes the value `ψ a`.
    simpa [f, q, pullback.lift_snd] using h_vanish i ψ hψ
  simpa [f] using h_eq

open _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant _root_.AlgebraicGeometry.LocallyOfFiniteType _root_.CategoryTheory.CartesianMonoidalCategory

/-- Let X be reduced, locally noetherian, flat and locally of finite type over a reduced locally
noetherian scheme S with finitely many complex points whose images are dense. Then the smooth
locus of X over S is dense in X. -/
lemma dense_smoothLocus_of_isDenseFamily {S : Scheme} [IsReduced S] [IsLocallyNoetherian S]
    {J : Type} [Finite J] {ξ : J → (Spec (.of ℂ) ⟶ S)} (hξ : IsDenseFamily ξ) {X : Scheme}
    (f : X ⟶ S) [LocallyOfFiniteType f] [Flat f] [IsReduced X] [IsLocallyNoetherian X] :
    Dense (f.smoothLocus : Set X) := by
  -- At a generic point `a` of `X` the stalks of `X` and `S` are fields. The second maps to `ℂ`,
  -- so it has characteristic zero and is perfect, and the extension is formally smooth.
  refine (dense_iff_closure_eq.2 genericPoints.closure).mono fun a ha ↦ ?_
  have hX : IsField (X.presheaf.stalk a) :=
    isField_stalk_of_closure_mem_irreducibleComponents _ a ha
  have hS : IsField (S.presheaf.stalk (f a)) :=
    IsLocalHom.isField (stalkMap_injective_of_flat f a) hX
  -- As `1 ≠ 0` in the stalk, some `ξ i` factors through it.
  obtain ⟨ψ⟩ : Nonempty (S.presheaf.stalk (f a) ⟶ .of ℂ) := by_contra fun h_empty ↦
    one_ne_zero (stalk_eq_zero_of_forall_factor hξ 1 fun _ ψ _ ↦ (h_empty ⟨ψ⟩).elim)
  let : Field (X.presheaf.stalk a) := hX.toField
  let : Field (S.presheaf.stalk (f a)) := hS.toField
  have : CharZero (S.presheaf.stalk (f a)) := ψ.hom.charZero
  have h_ft : (f.stalkMap a).hom.EssFiniteType := LocallyOfFiniteType.stalkMap f a
  algebraize [(f.stalkMap a).hom]
  exact Algebra.FormallySmooth.of_perfectField

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Completion
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- A reduction modulo `p` of the `p`-adic completion of `B` restricts to a reduction modulo `p`
of `B`. -/
lemma IsReductionMod.comp_algebraMap {q : PrincipalCompletion B p →+ X}
    (h_red : IsReductionMod p q) :
    IsReductionMod p (q.comp (algebraMap B (PrincipalCompletion B p)).toAddMonoidHom) := by
  obtain ⟨h_surj, h_exact⟩ : Surjective q ∧ Exact (fun x ↦ p • x) q := h_red
  refine ⟨h_surj.forall.mpr fun y ↦ ?_, fun x ↦ ?_⟩
  · -- `y` is an element of `B` plus a multiple of `p`, which `q` kills
    obtain ⟨x, z, hz⟩ : ∃ (x : B) (z : PrincipalCompletion B p),
        y - algebraMap B (PrincipalCompletion B p) x = p * z :=
      exists_dvd_sub_algebraMap y
    have hq : q (p * z) = 0 := (h_exact _).mpr ⟨z, nsmul_eq_mul p z⟩
    exact ⟨x, by simp [eq_add_of_sub_eq hz, hq]⟩
  · -- `p` divides `x` in the completion exactly when it does in `B`
    simpa [h_exact _, dvd_def, eq_comm] using pow_dvd_iff (π := (p : B)) (n := 1) (y := x)

end New.Variety

end Completion

/-! ## Comparisons with identity coefficient map as restrictions -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.ExtCocycles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

namespace Cocycle

variable (D : Cocycle F G)

/-- For a cocycle D from F to G, the class in Ext^1(F,G) of its extension G → E → F, viewed in
the total Ext group. -/
noncomputable abbrev cohomClass : TotalH F G := toTotalH D.shortExact_extension.extClass

attribute [local simp] _root_.GRHReadable.New.Variety.Cocycle.extension
/-- The class of a cocycle `D` compared with that of a short exact sequence `S`. Let
`α : F ⟶ S.X₃` and `β : G ⟶ S.X₁`, and let `σ c : F(c) → S.X₂(c)` lift `α` at each object `c`.
If the failure of `σ` to be natural along `f : c ⟶ d` is `D(f)` carried into `S.X₂(d)` by `β`
and `S.f`, then the class of `D` followed by `β` is `α` followed by the class of `S`. -/
lemma cohomClass_comp_eq_extClass {S : ShortComplex (AbFunctor C)} (hS : ShortExact S)
    (α : F ⟶ S.X₃) (β : G ⟶ S.X₁) (σ : ∀ c : C, F.obj c ⟶ S.X₂.obj c)
    (h_lift : ∀ c : C, σ c ≫ S.g c = α c)
    (h_cocycle : ∀ (c d : C) (f : c ⟶ d),
      σ c ≫ S.X₂.map f = D.component f ≫ β d ≫ S.f d + F.map f ≫ σ d) :
    D.cohomClass.comp (TotalH.homClass β) = pullbackAlong α hS.extClass.toTotalH := by
  -- Map `D.extension.X₂ = G × F` to `S.X₂` by `β ≫ S.f` on `G` and `σ` on `F`. This is natural
  -- by `h_cocycle` and gives a map of short exact sequences `D.extension ⟶ S`.
  let τ : D.extension.X₂ ⟶ S.X₂ :=
    { app c := ofHom (((β ≫ S.f).app c).hom.coprod (σ c).hom)
      naturality c d f := by simp [AddCommGrpCat.ext_iff, add_assoc, elementwise_of% h_cocycle] }
  have h_left : β ≫ S.f = D.extension.f ≫ τ := by aesop
  have h_right : τ ≫ S.g = D.extension.g ≫ α := by
    ext
    simp [τ, ← h_lift, ← S.f.comp_app_apply]
  have h_nat : D.shortExact_extension.extClass.comp (mk₀ β) (add_zero 1) =
      (mk₀ α).comp hS.extClass (zero_add 1) :=
    D.shortExact_extension.extClass_naturality hS ⟨β, τ, α, h_left, h_right⟩
  simp [comp_of, h_nat]

/-- If `α : F ⟶ F'` and `β : G ⟶ G'` intertwine the cocycles `D` and `D'`, the class of `D`
followed by `β` is `α` followed by the class of `D'`. -/
lemma cohomClass_naturality (D' : Cocycle F' G') (α : F ⟶ F') (β : G ⟶ G')
    (h_comm : ∀ (c d : C) (f : c ⟶ d), α.app c ≫ D'.component f = D.component f ≫ β.app d) :
    D.cohomClass.comp (TotalH.homClass β) = pullbackAlong α D'.cohomClass := by
  -- `α` lifts to `D'.extension.X₂ = G' × F'` by `x ↦ (0, α x)`
  let σ (c : C) : F.obj c ⟶ D'.extension.X₂.obj c := α.app c ≫ ofHom (AddMonoidHom.inr ..)
  refine D.cohomClass_comp_eq_extClass D'.shortExact_extension α β σ (fun c ↦ rfl) fun c d f ↦ ?_
  -- on `G'` this is `h_comm`, on `F'` the naturality of `α`
  have h_cd (x : F.obj c) : D'.component f (α.app c x) = β.app d (D.component f x) :=
    AddCommGrpCat.ext_iff.mp (h_comm c d f) x
  simp [σ, AddCommGrpCat.ext_iff, h_cd]

/-- Restricting the class of `D` along a functor `φ : C ⥤ C` gives the class of the cocycle
`f ↦ D(φ f)`. -/
lemma map_cohomClass_restrict {φ : C ⥤ C} :
    D.cohomClass.map (restrictAlong φ) =
      cohomClass ⟨fun f ↦ by exact D.component (φ.map f), by simp [cocycle_comp]⟩ :=
  map_extClass D.shortExact_extension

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
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.Pairings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.tangentCoords_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.Pic end GRHReadable.New.Pic
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pairings of line bundle classes on abelian schemes and their fpqc descent

This file studies classes of line bundles on commutative group schemes and abelian schemes. Line
bundles are cocycles (`New.LineBundle`), and `New.Pic` is written additively. For a class `c` and
points `x`, `y`, the pairing `New.Pic.pairing c x y` is the class (x + y)^*c − x^*c − y^*c + 0^*c.
The file proves rules for the pairing, a quasi-finiteness criterion, and stability of abelian
schemes under base change. It also treats the descent of identities between pairings along an fpqc
cover.

## Main definitions and results

* `New.Variety.locallyQuasiFinite_of_pull_picClass`: a map that pulls a class back to a nonzero
  multiple of an embedding class is locally quasi-finite.
* `New.Pic.ParallelogramLaw.pairing_nsmul_left`, `New.Variety.pairing_comm`,
  `New.Variety.pairing_comp`: rules for the pairing.
* `New.Variety.pull_nsmul_eq_sq_smul`: over a local ring, multiplication by `m` pulls `c` back to
  `m² c` if `c` satisfies the parallelogram law.

Notions from other files:
* `New.Pic.atPoint`: For c in Pic A and a T-point x of A, the pull-back x^*c in Pic T.
* `New.Pic.ParallelogramLaw`: (x + y)^*c + (x − y)^*c + 2·0^*c = 2(x^*c + y^*c) for all points.
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.LineBundle.IsProjEmbedding L s`: `L` embeds `X` in projective space over `S`: it is a linear
  system, `s` is proper, and points of one chart with the same coordinates and the same image in `S`
  are equal.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

/-! ## Quasi-finiteness, rules for the pairing, and multiplication by m -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Over _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.AffineSpace _root_.AlgebraicGeometry.AffineSpace _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.Pic _root_.AlgebraicGeometry.IsFinite _root_.CategoryTheory.MorphismProperty

variable {S : Scheme} {A B T : Over S}

variable [AddObj A]
  {c : Pic A.left} {S' : Scheme} (b : S' ⟶ S)
  {O : Type} [CommRing O] [ModuleObj O A] (x y z : T ⟶ A) (m : ℕ)

/-! ### The pairing of a class that satisfies the parallelogram law -/

namespace Variety

/-! ### Base change and products -/

variable {R : CommRingCat} {A : Over (Spec R)} [IsLocalRing R] [AddObj A] {c : Pic A.left}

/-! ### Group schemes over a local ring -/

/-- Let `A` be a commutative group scheme over a local ring and `c` a class in `Pic A` that
satisfies the parallelogram law `New.Pic.ParallelogramLaw`. Then the pull-back of `c` under
multiplication by a natural number `m` is `m² c`. -/
lemma pull_nsmul_eq_sq_smul (hc : c.ParallelogramLaw) (m : ℕ) :
    Pic.pull (m • 𝟙 A).left c = m ^ 2 • c := by
  change c.atPoint (m • 𝟙 A) = m ^ 2 • c
  induction m with
  | zero => simp
  | succ m ih =>
    -- As `0^* c = 0`, `pairing_nsmul_left` at `x = y = 𝟙 A` reads
    -- `(m + 1)^* c - m^* c - c = m • (2^* c - 2 • c)`; the parallelogram law gives `2^* c = 4 • c`.
    have h_id : c.atPoint (𝟙 A) = c := by simp [Pic.atPoint]
    have h_two : c.atPoint (𝟙 A + 𝟙 A) = 4 • c := by
      simpa [h_id, ← two_smul ℕ c, smul_smul] using hc (𝟙 A) (𝟙 A)
    have h_pair : c.atPoint ((m + 1) • 𝟙 A) - c.atPoint (m • 𝟙 A) - c = m • (4 • c - c - c) := by
      simpa [pairing, h_id, h_two, ← succ_nsmul] using hc.pairing_nsmul_left (𝟙 A) (𝟙 A) m
    linear_combination (norm := module) h_pair + ih

end Variety

end New

/-!
## Descent of pairing identities along an fpqc cover

A' is a base change to S of an abelian variety over a field, and f : A → A₁ is flat, surjective and
quasi-compact over S.

* `New.Variety.eq_pull_zero_section`: a class on A₁ × A' that is trivial on A × A' is pulled back
  from A₁ × 0.
* `New.Variety.pairing_eq_of_fpqc_cover`: an identity between two pairings that holds for points
  factoring through f holds for all points.

The idea: global functions on a base change of A' are constant along A'
(`New.Variety.hasConstFunctions_of_isPullback`), so a frame normalised along the zero section
descends.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.TangentCoordinates
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Étale coordinates at zero, infinitesimal points and unramified torsion

Let A be a commutative group scheme over S with an action of a ring O. The file studies the tangent
space of A at 0 through coordinate functions evaluated at points that vanish modulo a square-zero
ideal.

## Main definitions and results

* `New.IsSqZeroExt`, `New.IsInfinitesimal`, `New.tangentCoords`: square-zero extensions ψ, points
  that vanish modulo ker ψ, and their coordinates z(y) − z(0).
* `New.IsEtaleChart`, `New.exists_isEtaleChart`: étale coordinates; they exist on a smooth scheme.
* `New.IsLieChart`, `New.exists_isLieChart`: coordinates at 0 that are additive on infinitesimal
  points and in which O acts by matrices.
* `New.HasSignature`, `New.HasSignature.of_points`: the rank-one signature condition for ρ, b, b' on
  these matrices passes from a jointly injective family of ring maps to every map φ into a local
  ring for which φ(ρ b − ρ b') is a unit.
* `New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero`: torsion of invertible order in an abelian
  scheme over a local ring is unramified. The ideal I cutting out the locus where the section
  vanishes satisfies I ≤ I² by
  `New.IsInfinitesimal.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero`, so I = 0 by Nakayama's
  lemma.

Notions from other files:
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

noncomputable section

/-!
## Étale coordinates at 0, the Lie action and infinitesimal points

The tangent space at 0 of a commutative group scheme A over S, through coordinates. The coordinate
functions are sections over an open V. They are evaluated at ring-valued points through
`New.PointFn.ofSection`. `New.LandsIn t V` says that the point t lands in the open V, `AddObj A`
makes A a commutative group scheme over S (group structures on all Hom(T, A), functorial in T), and
`New.ModuleObj O A` is an action of the ring O on A (O-module structures on all groups Hom(T, A),
functorial in T).
-/

section TangentCoords

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TrivSqZeroExt _root_.CommRingCat _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Over _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing

namespace New

section Definitions

variable {S X : Scheme} {A : Over S} {ι O R M : Type} {B C C' D : CommRingCat} {V : A.left.Opens}
  (f : X ⟶ S) [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} (ψ : C ⟶ C') (z : ι → Γ(A.1, V))
  (y : Over.mk t ⟶ A) [CommRing O] [ModuleObj O A] [Fintype ι] [DecidableEq ι] [CommRing R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

/-! ### Square-zero extensions, charts and the conditions on the Lie action -/

/-- The projection R ⊕ M → R of the trivial square-zero extension is a square-zero extension. -/
instance isSqZeroExt_fstHom : IsSqZeroExt (ofHom (fstHom R R M).toRingHom) where
  coe_surjective := fst_surjective
  mul_eq_zero := by aesop

end Definitions

variable {S X : Scheme} {A : Over S} {ι O : Type} {B C C' D : CommRingCat} {V : A.left.Opens}
  {f : X ⟶ S} [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} {ψ : C ⟶ C'} {z : ι → Γ(A.1, V)}
  {y : Over.mk t ⟶ A} [CommRing O] [ModuleObj O A]

/-! ### Existence of charts; the signature condition -/

lemma IsInfinitesimal.smul (hy : IsInfinitesimal ψ y) (c : O) : IsInfinitesimal ψ (c • y) := by
  simp_all [IsInfinitesimal]

/-- A C-point y of A over t : Spec C → S that is infinitesimal for ψ : C → C' restricts to the zero
point along Spec C' → Spec C. -/
lemma IsInfinitesimal.map_comp_left (hy : IsInfinitesimal ψ y) :
    Spec.map ψ ≫ y.left = (0 : mk (Spec.map ψ ≫ t) ⟶ A).left :=
  congrArg (fun b : mk (Spec.map ψ ≫ t) ⟶ A ↦ b.left) hy

/-! ### Coordinates at 0 -/

end New

end TangentCoords

/-! ## Unramified torsion sections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.DimensionFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable {B : LatticeForm L} {b} {x y : V} {f : V → ℂ}

/-- Heisenberg law: if (L, B, χ) are Appell–Humbert data and E(bu, w) + E(u, bw) = E(u, w), the
normalised translation by y followed by that by x is exp(2πi E(bx, y)) times that by x + y. -/
lemma IsAppellHumbert.normalizedShift_normalizedShift
    (adj : ∀ u w : V, B.riemannForm (b u) w = B.riemannForm u w - B.riemannForm u (b w))
    {χ : V → ℂ} (h : IsAppellHumbert B χ) :
    normalizedShift B b x (normalizedShift B b y f) =
      B.riemannPhase (b x) y • normalizedShift B b (x + y) f := by
  -- The translations compose with the factor `exp (π i E(x, y))` (`thetaShift_thetaShift`); the
  -- multipliers at `x`, `y` and `x + y` contribute `exp (π i (E(b x, y) + E(b y, x)))`, and by
  -- `adj` `E(b y, x) = E(b x, y) - E(x, y)`.
  have h_exponent : B.riemannForm (b y) x = B.riemannForm (b x) y - B.riemannForm x y := by
    linear_combination adj y x - riemannForm_swap (B := B) (b x) y + riemannForm_swap (B := B) x y
  -- The scalar in front of `thetaShift B (x + y) f` on each side.
  have h_mult :
      (canonicalMultiplier B b y)⁻¹ *
          ((canonicalMultiplier B b x)⁻¹ * exp (Real.pi * I * B.riemannForm x y)) =
        B.riemannPhase (b x) y * (canonicalMultiplier B b (x + y))⁻¹ := by
    simp only [canonicalMultiplier, RealComplexForm.riemannPhase, coe_fourierChar_eq_exp,
      ← exp_neg, ← exp_add, map_add, LinearMap.add_apply]
    congr 1
    simp only [h_exponent]
    push_cast
    ring
  simp only [normalizedShift, LinearMap.smul_apply, map_smul, h.thetaShift_thetaShift x y,
    smul_smul, h_mult]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.TorsionSizes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.ThetaTori.LatticeForm end GRHReadable.New.ThetaTori.LatticeForm
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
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

open _root_.Function _root_.Complex _root_.Function.Complex _root_.NNReal _root_.Module _root_.Filter _root_.Submodule _root_.Set _root_.Quotient _root_.Module.Quotient _root_.Submodule.Quotient _root_.Set.Quotient _root_.ZSpan _root_.GRHReadable.New.thetaSpace

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}

/-! ### Definitions -/

variable (v : Valuation ℂ ℝ≥0) (B B' : LatticeForm L)

/-- For the size function φ of every twisted theta function of degree B, (sup φ)² ≤ C · sup_x
φ(x) φ(x + w), x over the torsion points. -/
def LatticeForm.HasShiftBound (w : ↥(torsionPoints L)) (C : ℝ≥0) : Prop :=
  ∀ φ ∈ B.sizes v, ∀ y : ↥(torsionPoints L),
    φ y ^ 2 ≤ C * ⨆ x : ↥(torsionPoints L), φ x * φ (x + w)

open _root_.GRHReadable.New.ThetaTori.LatticeForm

variable {v : Valuation ℂ ℝ≥0} {B B' : LatticeForm L} {χ g : V → ℂ}
  {φ ψ : ↥(torsionPoints L) → ℝ≥0} {C : ℝ≥0} {n : ℕ} {f : V → ℂ} {x y w : torsionPoints L}

/-! ### Products, translates and periodicity of sizes -/

/-- Let `φ` and `ψ` be sizes of degrees `B` and `B'`. For every torsion point `w` the function
`x ↦ φ x * ψ (x + w)` is a size of degree `B + B'`. -/
lemma mul_shift_mem_sizes (hφ : φ ∈ B.sizes v) (hψ : ψ ∈ B'.sizes v) (w : ↥(torsionPoints L)) :
    (fun x : ↥(torsionPoints L) ↦ φ x * ψ (x + w)) ∈ (B + B').sizes v := by
  obtain @⟨χ, f, ⟨hB, hB_pos, n, hn, hχ⟩, hf⟩ := hφ
  obtain @⟨χ', g, ⟨hB', hB'_pos, m, hm, hχ'⟩, hg⟩ := hψ
  obtain ⟨w, r, hr, hrw⟩ := w
  -- The product is the size of `f` times the translate of `g` by `w`. Translation twists the
  -- multiplier of `g` by `B'.riemannPhase l w`, a root of unity because a multiple `r • w` lies in
  -- `L`.
  have h_pos : IsPosRiemann (B + B') := by simp_all [pr_iff, add_pos]
  have h_order : ∀ l ∈ L, (χ * fun l ↦ χ' l * B'.riemannPhase l w) l ^ (n * m * r) = 1 := by
    intro l hl
    simpa [mul_pow, pow_mul, pow_right_comm _ n, ← exp_nsmul, hχ l hl, hχ' l hl, mul_assoc] using
      hB'.exp_riemannForm_pow_eq_one (nsmul_mem hl (n * m)) hrw
  have h_ample : IsAmpleType (B + B') (χ * fun l ↦ χ' l * B'.riemannPhase l w) :=
    ⟨hB.add (.mul_riemannPhase w), h_pos, n * m * r, mul_ne_zero (mul_ne_zero hn hm) hr, h_order⟩
  have h_eq : (B + B').sizeAt v (f * B'.thetaShift w g) =
      fun x : ↥(torsionPoints L) ↦ B.sizeAt v f x * B'.sizeAt v g (x + ⟨w, r, hr, hrw⟩) := by
    funext x
    rw [sizeAt_mul, Pi.mul_apply, hB'.sizeAt_thetaShift ⟨w, r, hr, hrw⟩ x]
  exact h_eq.subst (sizes.of_mem_thetaSpace h_ample (mul hf (hB'.thetaShift_mem hg w)))

variable [IsFullRankLattice L]

/-! ### Finiteness and density of torsion points -/

/-- A full-rank lattice `L` in `V` is cocompact: some compact set meets every coset of `L`. -/
lemma isCocompact_of_isFullRankLattice : L.toAddSubgroup.IsCocompact := by
  -- The fractional parts for a basis `b` of `L` lie in the ball of radius `∑ i, ‖b i‖`.
  let b := (finBasis ℤ L).ofZLatticeBasis ℝ
  refine ⟨_, isCompact_closedBall 0 (∑ i, ‖b i‖), fun x ↦ ⟨-floor b x, ?_, ?_⟩⟩
  · exact ((finBasis ℤ L).ofZLatticeBasis_span ℝ).le (-floor b x).2
  · -- the fractional part `x - floor b x` has norm at most `∑ i, ‖b i‖`
    simpa [neg_add_eq_sub, ZSpan.fract_apply] using norm_fract_le b x

/-- A continuous function that vanishes on lattices of arbitrarily small mesh is zero: suppose that
for linear maps `d` arbitrarily close to `0` there is a left inverse `c` of `d` such that `f`
vanishes on the preimage of `L` under `c`. Then `f = 0`. -/
lemma eq_zero_of_small_mesh (hf : Continuous f)
    (h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0) :
    f = 0 := by
  obtain ⟨K, hK, h_cover⟩ := isCocompact_of_isFullRankLattice (L := L)
  funext z
  by_contra hz
  -- If `f z ≠ 0`, then for `d` near 0 the function `f` has no zero on `z - d K`.
  have h_ne : ∀ᶠ d : V →L[ℂ] V in nhds 0, ∀ u ∈ K, f (z - d u) ∈ ({0}ᶜ : Set ℂ) :=
    hK.eventually_forall_mem (fun (d : V →L[ℂ] V) u ↦ f (z - d u)) {0}ᶜ (by aesop)
  refine h_small (h_ne.mono fun d hd ⟨c, hcd, h_zero⟩ ↦ ?_)
  -- But `u = l + c z ∈ K` for some `l ∈ L`, and then `c (z - d u) = -l` lies in `L`.
  obtain ⟨l, hl, hu⟩ := h_cover (c z)
  exact hd _ hu (h_zero _ (by simpa [hcd] using hl))

/-- A holomorphic function `f` on `V` that vanishes at all torsion points of `V / L` is zero. -/
lemma eq_zero_of_torsionPoints (hf : Differentiable ℂ f) (h_zero : ∀ x : torsionPoints L, f x = 0) :
    f = 0 := by
  -- The zero set of `f` contains `n⁻¹ L` for all `n ≠ 0`, lattices of mesh tending to 0.
  have h_mesh : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (1 : V →L[ℂ] V)) atTop (nhds 0) :=
    tendsto_inv_atTop_nhds_zero_nat.zero_smul_const 1
  -- for `d = n⁻¹ • 1` take `c = n • 1`: it inverts `d`, and `f` vanishes where `c y ∈ L`
  have h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0 := by
    refine h_mesh.frequently ((eventually_ne_atTop 0).frequently.mono fun n hn ↦ ?_)
    refine ⟨n, fun y ↦ ?_, fun y hy ↦ h_zero ⟨y, n, hn, hy⟩⟩
    simp [← smul_assoc, hn]
  exact eq_zero_of_small_mesh (L := L) hf.continuous h_small

omit [IsFullRankLattice L] in
/-- A fixed point argument for the constant in `New.ThetaTori.LatticeForm.HasShiftBound`, for a
family of degrees `B i` with translations `w i`. Suppose that some constant `D₀` serves every
`B i` with `w i`, and that whenever a constant `D` serves every `B i` with `w i`, the constant
`D * C` serves every `B i + B i` with `w i`. Then `C` serves every `B i` with `w i`. -/
lemma LatticeForm.HasShiftBound.of_doubling {ι : Sort*} (B : ι → LatticeForm L)
    (w : ι → torsionPoints L) (h_nonempty : ∃ D₀ : ℝ≥0, ∀ i : ι, (B i).HasShiftBound v (w i) D₀)
    (h_double : ∀ D : ℝ≥0, (∀ i : ι, (B i).HasShiftBound v (w i) D) →
      ∀ i : ι, (B i + B i).HasShiftBound v (w i) (D * C)) :
    ∀ i : ι, (B i).HasShiftBound v (w i) C := by
  -- `P D`: the constant `D` serves every degree `B i` with its translation `w i`; such a `D`
  -- is called admissible.
  let P (D : ℝ≥0) : Prop := ∀ i : ι, (B i).HasShiftBound v (w i) D
  have h_ne : Nonempty (Subtype P) := nonempty_subtype.mpr h_nonempty
  -- The infimum `D` of all admissible constants is admissible.
  set D : ℝ≥0 := ⨅ D' : Subtype P, D'.val
  have hD : P D := fun i φ hφ y ↦ le_iInf_mul fun D' : Subtype P ↦ D'.property i φ hφ y
  -- Apply `h_double` to the square `φ ^ 2` and take square roots: `√(D * C)` is admissible too.
  have hsqrt : P (sqrt (D * C)) := by
    intro i φ hφ
    have h_sq_mem : (fun x ↦ φ x * φ (x + 0)) ∈ (B i + B i).sizes v := mul_shift_mem_sizes hφ hφ 0
    simpa [← sq, ← le_sqrt_iff_sq_le, sqrt_mul] using h_double D hD i _ h_sq_mem
  -- Hence `D ^ 2 ≤ D * C`, that is `D ≤ C`.
  have hsq : D ^ 2 ≤ D * C :=
    le_sqrt_iff_sq_le.mp (ciInf_le' Subtype.val (⟨_, hsqrt⟩ : Subtype P))
  have hDC : D ≤ C := by nlinarith
  intro i φ hφ y
  calc φ y ^ 2 ≤ D * ⨆ x, φ x * φ (x + w i) := hD i φ hφ y
    _ ≤ C * ⨆ x, φ x * φ (x + w i) := by gcongr

omit [IsFullRankLattice L] in
lemma IsAmpleType.nsmul (h_ample : IsAmpleType B χ) (hn : n ≠ 0) : IsAmpleType (n • B) (χ ^ n) := by
  obtain ⟨m, hm, hχm⟩ := h_ample.finite_order
  exact ⟨h_ample.isAppellHumbert.nsmul n, h_ample.isPosRiemann.nsmul hn, m, hm,
    fun l hl ↦ by rw [Pi.pow_apply, pow_right_comm, hχm l hl, one_pow]⟩

omit [IsFullRankLattice L] in
/-- Let (L, B, χ) satisfy `New.ThetaTori.IsAmpleType`. For every form A and all large enough m,
m ≠ 0 and the Riemann form of m • B − A is positive. -/
lemma IsAmpleType.eventually_isPosRiemann_smul_sub (h_ample : IsAmpleType B χ) (A : LatticeForm L) :
    ∀ᶠ m : ℕ in atTop, m ≠ 0 ∧ IsPosRiemann (m • B + -A) := by
  -- For large `m` the form `B - m⁻¹ A` is positive; multiply it by `m`.
  have h_pos : ∀ᶠ m : ℕ in atTop, IsPosRiemann (B + -((m : ℝ)⁻¹ • A)) :=
    tendsto_inv_atTop_nhds_zero_nat.zero_smul_const A h_ample.isPosRiemann.eventually_add_neg
  filter_upwards [h_pos, eventually_ne_atTop 0] with m hm hm0
  exact ⟨hm0, by simpa [← smul_assoc, hm0] using hm.nsmul hm0⟩

end New.ThetaTori

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaGroup
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.tangentCoords_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lifts of morphisms to sections of line bundles, and theta structures on abelian schemes

A morphism `f : X' → X` and an isomorphism `f^* L ≅ L'` induce a map on global sections
`Φ : H⁰(L) → H⁰(L')`. Over a local ring `R`, these maps let translations of an abelian scheme act on
sections of a line bundle. For a theta structure on `N` indexed by a group `H`, it also gives a
bound on the exponent of `K([N])`, under further hypotheses.

## Main definitions and results

* `New.Variety.IsSectionLift`: `Φ` comes from some isomorphism `f^* L ≅ L'`;
  `New.Variety.IsTranslationLift` is the case of a translation; `New.Variety.coordSection` is the
  `j`-th coordinate section of a linear system.
* `New.Variety.exists_isSectionLift`, `New.Variety.IsSectionLift.picClass_eq`: a lift exists when
  `[L'] = f^* [L]`, and only then.
* `New.Variety.IsTranslationLift.mul`, `New.Variety.IsTranslationLift.pow`,
  `New.Variety.exists_isTranslationLift_iff`: lifts of translations multiply, and the translation by
  `z` lifts to `L`, over a local ring `R`, exactly when the pairing `New.Pic.pairing` of `[L]`
  vanishes on `z` and the identity, that is, when `z` lies in the kernel `K([L])`.
* `New.Variety.IsThetaStructure`: a linear system with coordinates indexed by a group `H`, permuted
  up to a cocycle by lifts of the maps `y ↦ ± y + η s`.
* `New.Variety.IsThetaStructure.pull_eq_of_picClass_eq`: rigidity of theta structures along a
  homomorphism.
* `New.Variety.IsThetaStructure.card_nsmul_eq_zero_of_isTranslationLift`: the order of `H` kills
  every section whose translation lifts to `N`, when `N` is a projective embedding; over a local
  ring these are the sections in `K([N])`.

Notions from other files:
* `New.LineBundle.pull`: the pull-back of the line bundle (U_i, g_ij) along p: Y → X, with cover
  p⁻¹U_i and transition functions p*g_ij.
* `New.LineBundle.IsLinearSystem`: L is a linear system, the model being g_ij = s_j / s_i on
  U_i = {s_i ≠ 0} for sections s_i without common zero.
* `New.HasConstFunctions`: for s : X → S, a function regular on all of X takes equal values at two
  ring-valued points with the same image under s.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.UniversalFamily` for sources.
-/

namespace New.Variety

/-!
## Lifts of a morphism to global sections

A line bundle `New.LineBundle` is a cover `U i` with a cocycle `g i j` of functions on ring-valued
points (`New.PointFn`); a section `s` (`IsSection`) has each `s i` regular on `U i` (`IsRegularOn`),
with `s i = g i j * s j` on `U i ∩ U j`; it lies in `H0` if also `s i = 0` off `U i`; an isomorphism
`M ≅ L` is a frame (`New.LineBundle.IsFrame`) of `L.mul M.inv`.
-/

section SectionLifts

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.AddMonObj

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
  {X : Over (Spec (CommRingCat.of R))} {X' : Over (Spec (CommRingCat.of R'))} {ι κ : Type}
  (L' : LineBundle X'.left κ) (L : LineBundle X.left ι) (f : X'.left ⟶ X.left)
  (Φ : L.H0 R → L'.H0 R') {Y : Over (Spec (CommRingCat.of R))} (F : Y ⟶ X) (h : L.IsLinearSystem)
  {N : LineBundle Y.1 κ} (φ : R →+* R') (hf : f ≫ X.hom = X'.hom ≫ Spec.map (CommRingCat.ofHom φ))
  {M : LineBundle X'.left ι} (e : M = L.pull f)

variable {L' L f Φ}

lemma coordSection_val (i j : ι) : (coordSection h j).val i = L.transition i j :=
  rfl

lemma isSection_val (s : L.H0 R) : L.IsSection s.val :=
  s.prop.1

/-- A lift `Φ` along `f` from sections of `L` to sections of `L'` exists only if `[L'] = f^* [L]` in
the Picard group. -/
lemma IsSectionLift.picClass_eq : IsSectionLift L' L f Φ → L'.picClass = L.picClass.pull f :=
  fun ⟨u, hu_frame, _⟩ ↦ picClass_eq_iff.mpr ⟨u, hu_frame⟩

/-! ### Construction of lifts -/

attribute [local simp] _root_.GRHReadable.New.Variety.H0_smul
/-- A frame `u` of `N ⊗ (F^* L)⁻¹` gives the `R`-linear map `s ↦ u * F^* s` on sections, which is
pull-back along `F` followed by `u`. -/
lemma exists_isPullbackVia (u : κ × ι → PointFn Y.left)
    (hu : (N.mul (L.pull F.left).inv).IsFrame u) :
    ∃ Φ : ↥(L.H0 R) →ₗ[R] ↥(N.H0 R), IsPullbackVia N L F.left Φ u := by
  obtain ⟨hu_sec, hu_unit⟩ := hu
  -- for each `s`: a section `r s` of `N` (`hr`) with `r s = u * F^* s` locally (`h_eq`)
  choose r hr h_eq _ using fun s : L.H0 R ↦
    exists_section_mul (𝟙 Y.left) hu_sec ((isSection_val s).pull F.left) (h_fibre := by simp)
  simp only [Category.comp_id] at h_eq
  -- it is additive and `R`-linear in `s`, as the local formula `h_eq` is
  refine ⟨⟨⟨fun s ↦ ⟨r s, hr s⟩, fun s s' ↦ ?_⟩, fun c s ↦ ?_⟩, ⟨hu_sec, hu_unit⟩, h_eq⟩
  all_goals
    refine H0_ext fun h₁ h₂ ↦ h₁.ext_of_dominant (𝟙 _) h₂ (L.pull F.left) fun a ↦ ?_
    simp +contextual [h_eq _ _ a, mul_add, mul_left_comm]

/-- If `[N] = F^* [L]` in the Picard group, there is an `R`-linear lift `Φ` of `F` from sections
of `L` to sections of `N`. -/
lemma exists_isSectionLift (h_cls : N.picClass = L.picClass.pull F.left) :
    ∃ Φ : L.H0 R →ₗ[R] N.H0 R, IsSectionLift N L F.left Φ := by
  -- an isomorphism `F^* L ≅ N` is a frame `u` of `N ⊗ (F^* L)⁻¹`
  obtain ⟨u, hu⟩ := picClass_eq_iff.mp h_cls
  obtain ⟨Φ, hΦ⟩ := exists_isPullbackVia F u hu
  exact ⟨Φ, u, hΦ⟩

/-- If a lift `Φ` along `f` sends each coordinate of `L` to `a` times the corresponding coordinate
of `L'`, then `f^* L = L'` as linear systems. -/
lemma IsSectionLift.pull_eq_of_coordSection {L' : LineBundle X'.left ι}
    (h' : L'.IsLinearSystem) {Φ : ↥(L.H0 R) → ↥(L'.H0 R')} {a : R'}
    (hΦ_lift : IsSectionLift L' L f Φ)
    (h_coord : ∀ j : ι, Φ (coordSection h j) = a • coordSection h' j) :
    L.pull f = L' := by
  obtain ⟨u, ⟨-, hu_unit⟩, hΦ⟩ := hΦ_lift
  -- two linear systems are equal once their coordinates are proportional at each point
  refine h'.ext_of_transition_eq_mul (h.pull f) fun i j k A t hi hj ↦ ?_
  -- the value of `Φ (coordSection h k)` at `t`, read on `L'` and on `L.pull f`
  let α : A := (preimage (t ≫ X'.hom)).hom a
  have h_val (k : ι) :
      α * L'.transition i k A t = u (i, j) A t * (L.pull f).transition j k A t :=
    calc α * L'.transition i k A t = (Φ (coordSection h k)).val i A t := by
          rw [h_coord, H0_smul, coordSection_val]
      _ = u (i, j) A t * (L.pull f).transition j k A t := hΦ (coordSection h k) i j A t hi hj
  -- at `k = i` this says `α = u (i, j) * transition j i`; cancel the unit `u (i, j)`
  have h_unit : IsUnit (u (i, j) A t) := hu_unit (i, j) A t (by tauto)
  rw [← h_unit.mul_right_inj, ← h_val, ← mul_assoc, ← h_val, L'.transition_self i A t hi, mul_one]

/-- The pull-back of sections `pullSections φ hf e` along `f` is a lift of `f` from sections of `L`
to sections of `M = f^* L`. -/
lemma isSectionLift_pullSections : IsSectionLift M L f (pullSections φ hf e) := by
  -- The isomorphism is the identity of `M = L.pull f`, given by the transition functions of `M`;
  -- in local coordinates this is the cocycle rule of a section `s` of `L`.
  subst e
  refine ⟨(L.pull f).transition.uncurry, ?_, fun s i a B t ↦ ?_⟩
  · simp_all [L.regular _ _ _, LineBundle.transition_trans, isUnit_transition, mul_right_comm,
      IsFrame, IsSection, IsRegularOn]
  · obtain ⟨⟨-, hs_cocycle⟩, -⟩ := s.prop
    exact hs_cocycle i a B (t ≫ f)

/-! ### Composition, uniqueness and injectivity -/

/-- Here `IsSectionLift L' L f Φ` means that `Φ : H⁰(L) → H⁰(L')` is pull-back of sections along
`f : X' ⟶ X` followed by some isomorphism `f^*L ≅ L'`. If `Θ` lifts `g : X'' ⟶ X'` from sections of
`L'` to sections of `L''` (over `R''`), and `Φ` lifts `f : X' ⟶ X` from sections of `L` to sections
of `L'`, then `Θ ∘ Φ` lifts the composite `g ≫ f` from sections of `L` to sections of `L''`. -/
lemma IsSectionLift.comp {X'' : Over (Spec (CommRingCat.of R''))} {μ : Type}
    {L'' : LineBundle X''.left μ} {g : X''.left ⟶ X'.left} {Θ : ↥(L'.H0 R') → ↥(L''.H0 R'')}
    (hΘ : IsSectionLift (R' := R'') (X' := X'') (κ := μ) L'' L' g Θ)
    (hΦ : IsSectionLift L' L f Φ) :
    IsSectionLift L'' L (g ≫ f) (Θ ∘ Φ) := by
  obtain ⟨v, hv⟩ := hΘ
  obtain ⟨u, hu⟩ := hΦ
  -- Let `T` be the trivial bundle on the cover of `L'.pull g`. The products
  -- `v (i, b) * g^* u (b, a)` form a frame of `M ⊗ T⁻¹`, where `M = L'' ⊗ ((g ≫ f)^* L)⁻¹`.
  let T : LineBundle X''.left κ := mk _ 1 (L'.pull g).cover
  let M := L''.mul (L.pull (g ≫ f)).inv
  have h_frame : ((M.mul T.inv).pull (𝟙 _)).IsFrame
      fun ((i, a), b) ↦ v (i, b) * pull g (u (b, a)) := by
    simp [M, T, IsFrame, IsSection, IsRegularOn] at hu hv ⊢
    grind [L'.transition_trans]
  -- Applied to the frame `1` of `T`, they glue to a frame `w` of `M`.
  have h_one : T.IsFrame 1 := by simp [T, IsFrame, IsSection, IsRegularOn]
  obtain ⟨w, ⟨⟨hw_reg, -⟩, -⟩, hw_eq, hw_frame⟩ :=
    exists_section_mul (𝟙 X''.left) h_frame.left h_one.left (h_fibre := by simp)
  refine ⟨w, hw_frame h_frame h_one, fun s i a ↦ ?_⟩
  -- Both sides are regular on `M.opens (i, a)`, and on the `b`-th member of the cover of
  -- `L'.pull g` both are `v (i, b) * g^* u (b, a) * (g ≫ f)^* s`.
  obtain ⟨⟨hΘΦ_reg, -⟩, -⟩ := (Θ (Φ s)).prop
  obtain ⟨⟨hs_reg, -⟩, -⟩ := s.prop
  have h_left : ((Θ (Φ s)).val i).IsRegularOn (M.opens (i, a)) := (hΘΦ_reg i).mono inf_le_left
  have h_right : (w (i, a) * pull (g ≫ f) (s.val a)).IsRegularOn (M.opens (i, a)) :=
    ((hw_reg (i, a)).mul ((hs_reg a).pull (g ≫ f))).mono (le_inf le_rfl inf_le_right)
  have h_local (b : κ) (A : CommRingCat) (t : Spec A ⟶ X''.left)
      (ht : LandsIn (t ≫ 𝟙 X''.left) (M.opens (i, a))) (htb : LandsIn t ((L'.pull g).opens b)) :
      (Θ (Φ s)).val i A (t ≫ 𝟙 X''.left) =
        (w (i, a) * pull (g ≫ f) (s.val a)) A (t ≫ 𝟙 X''.left) := by
    simp [M, T, IsFrame, IsSection, IsRegularOn] at hu hv hw_eq ht htb ⊢
    grind
  simpa [M] using h_left.ext_of_dominant (𝟙 _) h_right (L'.pull g) h_local

/-- If X' is a commutative group scheme over R' whose global functions are constant, two maps
Φ, Ψ: H⁰(L) → H⁰(L'), each pull-back along f followed by some isomorphism f^*L ≅ L', are
proportional: Φ(s) = cΨ(s) for all s, for some c in R'. -/
lemma IsSectionLift.exists_eq_smul {Ψ : L.H0 R → L'.H0 R'} [AddObj X']
    (hX : HasConstFunctions X'.hom) (hΦ_lift : IsSectionLift L' L f Φ)
    (hΨ_lift : IsSectionLift L' L f Ψ) :
    ∃ c : R', ∀ s : L.H0 R, Φ s = c • Ψ s := by
  obtain ⟨u, hu, hΦ⟩ := hΦ_lift
  obtain ⟨v, hv, hΨ⟩ := hΨ_lift
  -- The two frames differ by a global function: `u = c * v`; take its value at the zero section.
  obtain ⟨c, hc⟩ := hv.exists_eq_mul hu.left
  let zero : Spec (.of R') ⟶ X'.left := (0 : Over.mk (𝟙 _) ⟶ X').left
  refine ⟨PointFn.ofSection c _ zero, fun s ↦ H0_ext fun {i} h₁ h₂ ↦
    h₁.ext_of_dominant (𝟙 _) h₂ (L.pull f) fun a B t hi ha ↦ ?_⟩
  -- `c` is constant on fibres, so its value at `t` is the image of its value at zero.
  have hconst :
      (preimage (t ≫ X'.hom)).hom (PointFn.ofSection c _ zero) = PointFn.ofSection c B t := by
    simp [zero, ← isRegularOn_ofSection _ _, hX c _ _ t]
  rw [Category.comp_id] at hi ⊢
  have h_lands : LandsIn t ((L'.mul (L.pull f).inv).opens (i, a)) := by tauto
  simp [hconst, hΦ s i a B t hi ha, hΨ s i a B t hi ha, hc (i, a) B t h_lands, mul_assoc]

end SectionLifts

/-!
## Lifts of translations and theta structures

Rigidity and the bound on `K([N])` reduce to `New.Variety.IsThetaStructure.pull_eq_of_intertwines`.
-/

section ThetaStructure

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Over _root_.Submodule _root_.Module _root_.Set _root_.GRHReadable.AddChar _root_.AddChar
open scoped _root_.CategoryTheory.MonoidalCategory

attribute [local instance low] Fintype.ofFinite
open _root_.Nat (card)

variable {R : Type} [CommRing R] {A : Over (Spec ⟨R⟩)} {ι : Type}
  {L : LineBundle A.1 ι} [AddObj A] {z : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A}
  {Φ : Module.End R ↥(L.H0 R)} {H : Type} [AddCommGroup H]

/-- Lifts `Φ` and `Ψ` of the translations by `z` and by `w` compose to the lift `Φ * Ψ` of the
translation by `z + w`. -/
lemma IsTranslationLift.mul {w : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A}
    {Ψ : Module.End R ↥(L.H0 R)} (hΦ : IsTranslationLift L z Φ) (hΨ : IsTranslationLift L w Ψ) :
    IsTranslationLift L (z + w) (Φ * Ψ) := by
  simpa [← comp_left, add_assoc, IsTranslationLift, comp_add, Module.End.coe_mul] using hΦ.comp hΨ

/-- The translation by `z` lifts to `L` if and only if `z ∈ K([L])`, that is, the class
`⟨z, 𝟙 A⟩ = t_z^*[L] - [L]` vanishes in `Pic A`; the terms pulled back from the base are trivial
over the local ring `R`. -/
lemma exists_isTranslationLift_iff [IsLocalRing R] :
    (∃ Φ : Module.End R ↥(L.H0 R), IsTranslationLift L z Φ) ↔
      L.picClass.pairing (toUnit A ≫ z) (𝟙 A) = 0 := by
  -- both sides say that the translation by `z` keeps the class of `L`
  have h_cls : (∃ Φ : Module.End R ↥(L.H0 R), IsTranslationLift L z Φ) ↔
      L.picClass = L.picClass.pull (translation z).left :=
    ⟨fun ⟨_, hΦ⟩ ↦ hΦ.picClass_eq, exists_isSectionLift (translation z)⟩
  -- the pairing is `t_z^*[L] - [L]`: the terms at the section `z` and at `0` vanish
  have h_pair : L.picClass.pairing (toUnit A ≫ z) (𝟙 A) =
      L.picClass.atPoint (translation z) - L.picClass.atPoint (𝟙 A) := by
    simp [Pic.pairing, atPoint_toUnit_comp_eq_zero, atPoint_zero, add_comm]
  rw [h_cls, h_pair, Pic.atPoint, Pic.atPoint, Over.id_left, Pic.pull_id, sub_eq_zero, eq_comm]

/-! ### Theta structures -/

variable {Lg : AddSubgroup H} {η : H →+ (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A)}
  {N : LineBundle A.left H} {hN : N.IsLinearSystem} {c : H → AddChar H R}

/-- Write `X t` and `X' t` for the coordinates `coordSection hN t` and `coordSection hN' t` of the
theta structures `h` and `h'`. Assume that the coordinates of `N` span `H⁰(N)` (`h_span`). Let
`U s` send `X t` to `c s t • X (s + t)`, and let `T : H⁰(N') → H⁰(N)` be a lift of `f : A ⟶ A'` with
`T (X' s) = U s (T (X' 0))` for all `s`. Then `f^* N' = N` as linear systems. -/
lemma IsThetaStructure.pull_eq_of_intertwines (h : IsThetaStructure Lg η hN c) [Finite H]
    (h_span : span R (range (coordSection hN)) = ⊤)
    {A' : Over (Spec (CommRingCat.of R))} [AddObj A']
    {η' : H →+ (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A')}
    {N' : LineBundle A'.left H} {hN' : N'.IsLinearSystem} {c' : H → AddChar H R}
    (h' : IsThetaStructure Lg η' hN' c') {f : A.left ⟶ A'.left}
    {T : ↥(N'.H0 R) → ↥(N.H0 R)} {U : H → Module.End R (N.H0 R)}
    (hU : ∀ s t : H, U s (coordSection hN t) = c s t • coordSection hN (s + t))
    (hT : IsSectionLift N N' f T)
    (h_intertwine : ∀ s : H, T (coordSection hN' s) = U s (T (coordSection hN' 0))) :
    N'.pull f = N := by
  -- It is enough that `T (X' 0)` is a multiple `a • X 0`: by `h_intertwine` and `hU`, `T` then
  -- sends `X' s` to `a • X s`. To find `a`, apply the sum `P` of the `U (-l)`, `l ∈ Lg`, to
  -- `T (X' 0)`. First apply `U t` to `X l = X 0`.
  have h_shift (l : H) (hl : l ∈ Lg) (t : H) :
      coordSection hN (t + l) = c t (-l) • coordSection hN t := by
    -- `U t` sends `X l = X 0` to `c t l • X (t + l)` and to `c t 0 • X t = X t`
    have h_Ut : c t (-l) • U t (coordSection hN l) = c t (-l) • U t (coordSection hN 0) := by
      rw [h.coordSection_eq_of_mem l hl]
    simpa [hU, ← map_add_eq_mul, smul_smul] using h_Ut
  let P : End R (N.H0 R) := ∑ l : Lg, U (-l)
  -- by `h_shift`, `P` multiplies `X t` by `∑ l, c t l ^ 2`, which is `0` for `t ∉ Lg`
  -- (`h.sum_sq_eq_zero`); for `t ∈ Lg` the coordinate `X t` is `X 0`
  have hP_coord (t : H) : P (coordSection hN t) ∈ R ∙ coordSection hN 0 := by
    by_cases ht : t ∈ Lg
    · simp_all [P, h.coordSection_eq_of_mem, nsmul_mem]
    · simp_all [P, ← sq, h.sum_sq_eq_zero, ← h.neg_eq_swap t, add_comm _ t, ← Finset.sum_smul,
        smul_smul]
  -- the coordinates span, so the image of `P` lies in the line through `X 0`
  have h_le : span R (range (coordSection hN)) ≤ (R ∙ coordSection hN 0).comap P :=
    span_le.mpr (forall_mem_range.mpr hP_coord)
  have hP : P (T (coordSection hN' 0)) ∈ R ∙ coordSection hN 0 := h_le (h_span.ge mem_top)
  -- `U (-l) (T (X' 0)) = T (X' (-l)) = T (X' 0)`, so `P` multiplies `T (X' 0)` by the order of
  -- `Lg`, a unit of `R`
  have h_unit : IsUnit (card Lg : R) :=
    isUnit_of_dvd_unit Lg.card_addSubgroup_dvd_card.natCast h.isUnit_card
  obtain ⟨a, ha⟩ : ∃ a : R, a • coordSection hN 0 = T (coordSection hN' 0) := by
    rw [← mem_span_singleton, ← smul_mem_iff_of_isUnit _ h_unit]
    simpa [P, ← h_intertwine, h'.coordSection_eq_of_mem, Nat.cast_smul_eq_nsmul] using hP
  -- a lift of `f` that sends each `X' s` to `a • X s` forces `f^* N' = N`
  have h_coord (s : H) : T (coordSection hN' s) = a • coordSection hN s := by
    simpa [← ha, hU] using h_intertwine s
  exact hT.pull_eq_of_coordSection hN' hN h_coord

/-- Rigidity. Let `N` on `A` and `N'` on `A'` be theta structures over the ring `R` for the same
finite group `H` of odd order and the same subgroup `Lg`. Assume that global functions on `A` are
constant on the fibres over `R` (`h_const`) and that the coordinates of `N` span `H⁰(N)` (`h_span`).
If a homomorphism `f: A ⟶ A'` carries `η` to `η'` and `[N] = f^* [N']` in the Picard group, then
`f^* N' = N` as linear systems: `f` matches the coordinates. -/
lemma IsThetaStructure.pull_eq_of_picClass_eq (h : IsThetaStructure Lg η hN c) [Finite H]
    (h_const : HasConstFunctions A.hom) (h_span : span R (range (coordSection hN)) = ⊤)
    {A' : Over (Spec (CommRingCat.of R))} [AddObj A']
    {η' : H →+ (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A')}
    {N' : LineBundle A'.left H} {hN' : N'.IsLinearSystem} {c' : H → AddChar H R}
    (h' : IsThetaStructure Lg η' hN' c') (h_odd : Odd (card H)) (f : A ⟶ A') [IsAdditive f]
    (hη : ∀ s : H, η s ≫ f = η' s) (h_cls : N.picClass = N'.picClass.pull f.left) :
    N'.pull f.left = N := by
  -- Take a lift `T` of `f`. It intertwines the lifts `U' m s` and `U m s` up to scalars, which
  -- cancel in the relation `h_rel` between `U 1 (s + s)`, `U 1 s` and `U (-1) 0`. As `card H` is
  -- odd, every element of `H` is some `s + s`, and `pull_eq_of_intertwines` applies.
  obtain ⟨T, hT⟩ := exists_isSectionLift f h_cls
  choose U hU U_coord using h.theta_law
  choose U' hU' U'_coord using h'.theta_law
  -- By `hη`, `T ∘ U' m s` and `U m s ∘ T` lift the same map `A ⟶ A'`, so they are proportional.
  have h_scalar (m : ℤˣ) (s : H) : ∃ b : R, ∀ v, T (U' m s v) = b • U m s (T v) := by
    -- `f` is additive and carries `η s` to `η' s`, so it intertwines `y ↦ m y + η s` on `A` and
    -- `y ↦ m y + η' s` on `A'`
    have h_map : (((m : ℤ) • 𝟙 A) ≫ translation (η s)).left ≫ f.left =
        f.left ≫ (((m : ℤ) • 𝟙 A') ≫ translation (η' s)).left := by
      simp [← comp_left, hη, AddGrpObj.zsmul_comp, comp_add, add_comp]
    have h_lift : IsSectionLift N N' (f.left ≫ (((m : ℤ) • 𝟙 A') ≫ translation (η' s)).left)
        (U m s ∘ T) := by simpa only [h_map] using (hU m s).comp hT
    exact (hT.comp (hU' m s)).exists_eq_smul h_const h_lift
  choose b hb using h_scalar
  -- Both sides send the coordinate `coordSection hN t` to a multiple of `coordSection hN (s - t)`.
  have h_rel (s : H) : U 1 (s + s) * U (-1) 0 * U 1 s = U 1 s * U (-1) 0 := by
    refine LinearMap.ext_on_range h_span ?_
    -- The scalars agree, since each `c s` is a character of `H` and `c s (-t) = c t s`.
    have h_coeff (t : H) :
        c s t * (c 0 (s + t) * c (s + s) (-s + -t)) = c 0 t * c s (-t) := by
      grind only [IsThetaStructure, map_add_eq_mul, add_neg_cancel]
    simp [U_coord, smul_smul, h_coeff]
  -- Moving `T` to the right gives the scalar `b 1 s * b (-1) 0` on both sides.
  have h_transfer (s : H) (v : N'.H0 R) :
      T (U' 1 s (U' (-1) 0 v)) = U 1 (s + s) (T (U' (-1) 0 (U' 1 s v))) := by
    have h_rel_T : (b 1 s * b (-1) 0) • U 1 s (U (-1) 0 (T v)) =
        (b 1 s * b (-1) 0) • U 1 (s + s) (U (-1) 0 (U 1 s (T v))) := by
      rw [← Module.End.mul_apply, ← h_rel s]
      rfl
    simpa only [hb, map_smul, smul_smul, mul_comm] using h_rel_T
  have hU_one (s t : H) : U 1 s (coordSection hN t) = c s t • coordSection hN (s + t) := by
    simpa using U_coord 1 s t
  -- as `card H` is odd, every element of `H` is `s + s` for some `s`
  have h_two : Function.Surjective fun s : H ↦ 2 • s :=
    h_odd.coprime_two_right.nsmul_right_bijective.surjective
  refine h.pull_eq_of_intertwines h_span h' hU_one hT (h_two.forall.mpr fun s ↦ ?_)
  -- At `v = coordSection hN' (-s)` both sides carry the unit `c' s s`.
  simpa [U'_coord, h'.neg_eq_swap, two_smul, ((c' s).val_isUnit s).smul_left_cancel] using
    h_transfer s (coordSection hN' (-s))

end ThetaStructure

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaNormality.NormalGeneration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- If `u * a * b = 1`, then the weighted product `d * (u * (b * x / q * (a * y)))` equals
`q⁻¹ * (d * (x * y))`. -/
lemma mul_mul_div_mul_eq_inv_mul_of_mul_mul_eq_one {u a b : ℂ} (h : u * a * b = 1)
    (d x y q : ℂ) : d * (u * (b * x / q * (a * y))) = q⁻¹ * (d * (x * y)) := by
  linear_combination q⁻¹ * d * x * y * h

namespace New

open _root_.Module _root_.LinearMap _root_.Fintype _root_.Function _root_.QuotientAddGroup _root_.ValuationRing

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B]

omit hB in
/-- If a natural number `N` that is a unit of the ring `O` kills the dual lattice modulo `L`, then
the order of the dual lattice modulo `L` is a unit of `O`. -/
lemma IsAppellHumbert.isUnit_natCard_dualLattice_quotient_of_nsmul_mem
    (hB : IsAppellHumbert B χ) {O : Type*} [CommRing O] {N : ℕ} (hN : IsUnit (N : O))
    (hN_kills : ∀ a ∈ B.dualLattice, N • a ∈ L) :
    IsUnit (Nat.card (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup) : O) := by
  have h_finite : Finite (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup) :=
    hB.finite_dualLattice_quotient
  have kills : ∀ s : B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup, N • s = 0 :=
    mk_surjective.forall.mpr fun a ↦ (eq_zero_iff _).mpr (hN_kills a a.property)
  exact isUnit_of_dvd_unit (card_dvd_exponent_nsmul_rank' _ kills).natCast (mod_cast hN.pow _)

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

open _root_.Module _root_.Submodule _root_.NNReal _root_.Valuation _root_.MvPolynomial _root_.Set _root_.IsLocalRing _root_.Module.IsLocalRing

variable {ι V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} {B : LatticeForm L} {χ g : V → ℂ} {u : V} {f : V → ℂ}
  {v : Valuation ℂ ℝ≥0} {r a : ℕ} {M : Submodule v.valuationSubring (V → ℂ)} (R : Type*)
  {A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) (m : ℕ)

/-- The m-th power of the R-span of the x_i in A, that is, the values at x of the forms of
degree m over R. -/
abbrev formSpan : Submodule R A := span R (range x) ^ m

/-- Evaluation at `x` maps the homogeneous polynomials of degree `m` over `R` onto
`New.ThetaTori.formSpan R x m`. -/
lemma map_homogeneousSubmodule_eq_formSpan :
    (homogeneousSubmodule ι R m).map (aeval x).toLinearMap = formSpan R x m := by
  simp [Submodule.map_pow, ← homogeneousSubmodule_one_pow R m, map_span,
    homogeneousSubmodule_one_eq_span_X, ← range_comp']

/-- p is a primitive integral scaling of w: p_j = w_j/s for one complex s and all j, and some
coordinate p_c is a unit of the valuation ring. -/
def IsIntegralCoords (w : ι → ℂ) (p : ι → v.valuationSubring) : Prop :=
  ∃ s : ℂ, (∀ j : ι, p j = w j / s) ∧ ∃ c : ι, v (p c) = 1

/-- The theta norm is homogeneous: ‖c • f‖ = v(c) ‖f‖. -/
lemma thetaNorm_smul (c : ℂ) : B.thetaNorm v (c • f) = v c * B.thetaNorm v f := by
  have h_size : B.sizeAt v (c • f) = fun x ↦ v c * B.sizeAt v f x :=
    funext fun x ↦ by simp [LatticeForm.sizeAt]
  simp only [LatticeForm.thetaNorm, h_size, NNReal.mul_iSup]

/-- The theta norm of `f ^ a`, taken for the form `a • B`, is the `a`-th power of the theta norm
of `f`. -/
lemma thetaNorm_pow : (a • B).thetaNorm v (f ^ a) = B.thetaNorm v f ^ a := by
  have h_size : (a • B).sizeAt v (f ^ a) = fun x ↦ B.sizeAt v f x ^ a := sizeAt_pow
  simp only [LatticeForm.thetaNorm, h_size, NNReal.iSup_pow]

/-- Let `r ≠ 0`, and let `L₀` contain every `u` with `r • u ∈ L`. Then the dual lattice of `L₀`
for the form `r • B` lies in the dual lattice of `L` for `B`. -/
lemma dualLattice_nsmul_le {L₀ : Submodule ℤ V} (hr : r ≠ 0) (h : ∀ u : V, r • u ∈ L → u ∈ L₀) :
    (r • B).dualLattice (L := L₀) ≤ B.dualLattice := by
  -- For l in L the vector l / r lies in L₀, and pairing it for r • B is pairing l for B.
  intro u hu l hl
  simpa [hr, h, hl, ← smul_assoc] using hu ((r⁻¹ : ℝ) • l)

end New.ThetaTori
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AdelicFrames
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n]
  {β : Matrix n n E} (x : GL n (𝔸f E)) (z : GL n E) (J : Matrix n n ℂ)

/-! ### Reflections and the signature condition -/

/-- Every conjugate of a reflection is a reflection. -/
lemma IsReflection.conj {J : Matrix n n ℂ} (z : GL n ℂ) (hJ : IsReflection J) :
    IsReflection (z.val * J * z⁻¹.val) := by
  obtain ⟨u, w, h_dot, rfl⟩ := hJ
  -- The new line is `z u` and the new form is `w z⁻¹`.
  refine ⟨z.val *ᵥ u, w ᵥ* z⁻¹.val, by simpa [dotProduct_mulVec] using h_dot, ?_⟩
  simp [mul_sub, sub_mul, mul_vecMulVec, vecMulVec_mul]

end New.Variety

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

/-!
## Period maps: dimension, conjugation and complex multiplication

Linear algebra of a period map `Q : (E ⊗ ℝ)ⁿ ≃ V`, a real isomorphism from
`New.Variety.RealVectors E n` onto a complex vector space.

* `New.Variety.IsPeriodMap.ratConj_eq`: a complex linear map induced by `z ∈ GL n E` conjugates the
  two complex structures.
-/

section PeriodMultiplication

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.Module _root_.Matrix.Module _root_.Fintype

namespace New.Variety

variable (E : Type _) (n : Type) [Field E] [CMBase E] [Fintype n]

variable {E n} [DecidableEq n] {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
  {ℓ : Matrix n n ℂ} {Q : RealVectors E n ≃L[ℝ] V}

/-- Let `Q` and `R` be period maps for the matrices `ℓ` and `J` (hypotheses `hQ`, `hR`). If a
complex linear map `F` corresponds under them to a matrix `z ∈ GL n E` (hypothesis `hF`), then
`z ℓ z⁻¹ = J` at `v₀`. -/
lemma IsPeriodMap.ratConj_eq (hQ : IsPeriodMap ℓ Q) {J : Matrix n n ℂ}
    {R : RealVectors E n ≃L[ℝ] V'} (hR : IsPeriodMap J R) {z : GL n E} (F : V →ₗ[ℂ] V')
    (hF : ∀ w : RealVectors E n, F (Q w) = R (realVecAction z w)) :
    ratConj z ℓ = J := by
  -- It suffices to show `z * ℓ = J * z` at `v₀`, tested on a vector `u`.
  refine (z.map _).mul_inv_eq_iff_eq_mul.mpr (ext_iff_mulVec.mpr fun u ↦ ?_)
  -- Apply `R.symm ∘ F` to the period equation of `Q` at the vector that is `u` at every place, and
  -- read off the component at `v₀`. By `hF` the left side is `i z ℓ u`; by `ℂ`-linearity of `F`,
  -- `hF` and `hR` the right side is `i J z u`.
  have h_period := congrArg (fun (y : V) (i : n) ↦ R.symm (F y) i v₀) (hQ fun k : n ↦ u k • 1)
  simpa [hF, ← hR _, funext_iff] using h_period

end New.Variety

end PeriodMultiplication

/-! ## Linear maps to the adelic torsion module -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.HolomorphicFamilies
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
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

instance instValuativeArcSubtypeComplexMemValuationSubring (V : ValuationSubring ℂ) : ValuativeArc V := ⟨_, rfl⟩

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


