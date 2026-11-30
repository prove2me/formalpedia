-- Prove2me | Definitions.hex_ac.hex_37.Def_definable_saturated_scotts_47
-- name    : definable_saturated_scotts_47
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:52:43.302665+00:00
-- url     : https://prove2.me/theorems/ac3755b3-b8f0-5a28-a640-1d33d4ce8cb9
-- title:
--   Definable saturated arithmetic: forcing and category library (part 47)
-- statement:
--   Part 47 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductCategoryRefinement, Scotts.Cohen.ProductHereditaryFormula, Scotts.Cohen.ProductSupportedGraphs, Scotts.Cohen.ProductUniformizationConull, Scotts.Cohen.ProductArithmeticLowerRegularity, Scotts.Forcing.BooleanPrefixBitQuery, Scotts.Cohen.ProductBooleanBitConstancy, Scotts.Cohen.ProductBooleanCategoryFinalSegments, ... (13 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_ce.hex_ec.Def_definable_saturated_scotts_46
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
import Mathlib.Order.SetNotation
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
import Mathlib.Order.Zorn
import Mathlib.Probability.ProductMeasure
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Cohen_ProductCategoryRefinement
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Product cylinder refinement and rectangle positivity

Fresh right-coordinate reals exclude nullity of every nonempty cylinder
difference and every finite pair rectangle. Only the right support of one
positive product rectangle is used; the left factor is arbitrary. Conditional
local decision can therefore be restricted to literal ground refinements of
a prescribed cylinder without strengthening its original condition to top.
-/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Lattice Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCoordinateFactors OpenReading
open scoped Flypitch

variable {I X : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]

theorem nullOverValue_pattern_difference_eq_bot (S : Set I) (hS : S.Countable)
    (p q : Condition ℕ) (hqp : ¬ q.value ≤ p.value) :
    nullOverValue (embedding (X := X) S)
      (fun r => bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ) = ⊥ := by
  classical
  let E := fun r : bSet (ProductAlgebra.Algebra X (Set I)) =>
    bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ
  let Γ := nullOverValue (embedding (X := X) S) E
  apply not_ne_iff.mp
  intro hne
  have hΓ : ⊥ < Γ := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Γ hΓ
  obtain ⟨T, hT, hbT⟩ := exists_countable_support b
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal (S ∪ T) (hS.union hT)
  let r := ProductRealPairGenerics.coordinateReal (X := X) e
  have hreal : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega :=
    ProductRealPairGenerics.coordinateReal_real e
  have hgen : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ baseGenericValue (embedding S) r :=
    (baseGenericValue_top_iff _ _).mpr
      (ProductFreshGenerics.fresh_real_meets_base_dense_names S e (fun n hn => he n (Or.inl hn)))
  have havoid : Γ ≤ (E r)ᶜ :=
    (le_inf le_rfl (le_top.trans (le_inf hreal hgen))).trans
      ((le_nullOverValue_iff (embedding (X := X) S) E Γ).mp le_rfl r)
  have hread : E r = rightHom (X := X) (coordinateRealHom e (q.value ⊓ p.valueᶜ)) := by
    dsimp only [E, r]
    rw [ProductRealPairGenerics.coordinateReal_pattern,
      ProductRealPairGenerics.coordinateReal_pattern, map_inf, map_compl', map_inf, map_compl']
  have hnonzero : q.value ⊓ p.valueᶜ ≠ ⊥ := fun hz =>
    hqp (disjoint_compl_right_iff.mp (disjoint_iff_inf_le.mpr hz.le))
  have hjpos : ⊥ < coordinateRealHom e (q.value ⊓ p.valueᶜ) := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    exact hnonzero ((coordinateRealHom_injective e)
      (hz.trans (map_bot (coordinateRealHom e)).symm))
  have hdisj : Disjoint T (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    exact he n (Or.inr hi)
  have hright : ⊥ < b ⊓ coordinateRealHom e (q.value ⊓ p.valueᶜ) :=
    supported_inf_pos hdisj hbT (coordinateProjection_preimage_supported _ _) hb hjpos
  have hpos : ⊥ < rectangle a (b ⊓ coordinateRealHom e (q.value ⊓ p.valueᶜ)) :=
    (rectangle_pos_iff _ _).mpr ⟨ha, hright⟩
  have hle : rectangle a (b ⊓ coordinateRealHom e (q.value ⊓ p.valueᶜ)) ≤ Γ ⊓ E r := by
    rw [hread, rectangle, map_inf]
    exact le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans hab)
      (inf_le_right.trans inf_le_right)
  exact not_le_of_gt hpos
    (hle.trans ((inf_le_inf_right _ havoid).trans_eq compl_inf_eq_bot))

theorem nullValue_pattern_difference_eq_bot (p q : Condition ℕ)
    (hqp : ¬ q.value ≤ p.value) :
    nullValue (X := X) (I := I)
      (fun r => bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ) = ⊥ := by
  apply bot_unique
  exact iSup_le fun S =>
    (nullOverValue_pattern_difference_eq_bot S.val S.property p q hqp).le

theorem nullOverValue_pair_rectangle_eq_bot (S : Set I) (hS : S.Countable)
    (p q : Condition ℕ) :
    nullOverValue (embedding (X := X) S) (ProductRealPairGenerics.pairPredicate (fun x y =>
      bitPattern (nameBits x) p ⊓ bitPattern (nameBits y) q)) = ⊥ := by
  classical
  let R := fun x y : bSet (ProductAlgebra.Algebra X (Set I)) =>
    bitPattern (nameBits x) p ⊓ bitPattern (nameBits y) q
  let Γ := nullOverValue (embedding (X := X) S) (ProductRealPairGenerics.pairPredicate R)
  apply not_ne_iff.mp
  intro hne
  have hΓ : ⊥ < Γ := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Γ hΓ
  obtain ⟨T, hT, hbT⟩ := exists_countable_support b
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal (S ∪ T) (hS.union hT)
  let x := ProductRealPairGenerics.coordinateReal (X := X) e
  let px := coordinateRealHom e p.value
  have hTe : Disjoint T (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    exact he n (Or.inr hi)
  have hxpos : ⊥ < b ⊓ px := supported_inf_pos hTe hbT
    (ProductRealPairGenerics.coordinateReal_pattern_source_support e p) hb
    (ProductRealPairGenerics.coordinate_pattern_source_pos e p)
  obtain ⟨f, hf, _, _⟩ := exists_fresh_coordinateReal ((S ∪ T) ∪ Set.range e)
    ((hS.union hT).union (Set.countable_range e))
  let y := ProductRealPairGenerics.coordinateReal (X := X) f
  let py := coordinateRealHom f q.value
  have hTf : Disjoint (T ∪ Set.range e) (Set.range f) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    rcases hi with hi | hi
    · exact hf n (Or.inl (Or.inr hi))
    · exact hf n (Or.inr hi)
  have hpositive : ⊥ < (b ⊓ px) ⊓ py := supported_inf_pos hTf
    ((hbT.mono Set.subset_union_left).inter
      ((ProductRealPairGenerics.coordinateReal_pattern_source_support e p).mono
        Set.subset_union_right))
    (ProductRealPairGenerics.coordinateReal_pattern_source_support f q) hxpos
    (ProductRealPairGenerics.coordinate_pattern_source_pos f q)
  have hef : Disjoint (Set.range e) (Set.range f) := hTf.mono_left Set.subset_union_right
  let rs : Bool → bSet (ProductAlgebra.Algebra X (Set I)) := fun k => if k then y else x
  let z := realPairCode rs
  have hzg : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ baseGenericValue (embedding S) z :=
    (baseGenericValue_top_iff _ _).mpr
      (ProductRealPairGenerics.realPairCode_coordinate_generic S e f hef
        (fun n hn => he n (Or.inl hn)) (fun n hn => hf n (Or.inl (Or.inl hn))))
  have havoid : Γ ≤ (ProductRealPairGenerics.pairPredicate R z)ᶜ :=
    (le_inf le_rfl (le_top.trans (le_inf (realPairCode_real rs) hzg))).trans
      ((le_nullOverValue_iff (embedding (X := X) S)
        (ProductRealPairGenerics.pairPredicate R) Γ).mp le_rfl z)
  have hread : ProductRealPairGenerics.pairPredicate R z = rightHom (X := X) (px ⊓ py) := by
    rw [ProductRealPairGenerics.pairPredicate_code R
      (fun _ => B_ext_inf (bitPattern_ext_real p) B_ext_const)
      (fun _ => B_ext_inf B_ext_const (bitPattern_ext_real q)) rs
      (fun k => by cases k <;> exact ProductRealPairGenerics.coordinateReal_real _)]
    dsimp only [R, rs, x, y]
    simp only [Bool.false_eq_true, ite_false, ite_true,
      ProductRealPairGenerics.coordinateReal_pattern, map_inf, px, py]
  rw [hread] at havoid
  have hpos : ⊥ < rectangle a ((b ⊓ px) ⊓ py) :=
    (rectangle_pos_iff _ _).mpr ⟨ha, hpositive⟩
  have hle : rectangle a ((b ⊓ px) ⊓ py) ≤ Γ ⊓ rightHom (px ⊓ py) := by
    rw [rectangle, map_inf, map_inf, map_inf]
    refine le_inf ?_ ?_
    · exact (le_inf inf_le_left
        (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans hab
    · exact le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (inf_le_right.trans inf_le_right)
  exact not_le_of_gt hpos
    (hle.trans ((inf_le_inf_right _ havoid).trans_eq compl_inf_eq_bot))

theorem nullValue_pair_rectangle_eq_bot (p q : Condition ℕ) :
    nullValue (X := X) (I := I) (ProductRealPairGenerics.pairPredicate (fun x y =>
      bitPattern (nameBits x) p ⊓ bitPattern (nameBits y) q)) = ⊥ := by
  apply bot_unique
  exact iSup_le fun S => (nullOverValue_pair_rectangle_eq_bot S.val S.property p q).le

/-- Both containment and the local-decision premise retain the original
arbitrary product condition. The refinement index is entirely ground data. -/
theorem local_decision_refine (Γ : ProductAlgebra.Algebra X (Set I)) (p : Condition ℕ)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hinside : ∀ r, Γ ⊓ E r ≤ bitPattern (nameBits r) p)
    (hdecision : Γ ⊓ (nullValue E)ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ)) :
    Γ ⊓ (nullValue E)ᶜ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      nullValue (fun r => bitPattern (nameBits r) q.val ⊓ (E r)ᶜ) := by
  classical
  apply (le_inf inf_le_left hdecision).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  by_cases hqp : q.value ≤ p.value
  · exact inf_le_right.trans (le_iSup_of_le ⟨q, hqp⟩ le_rfl)
  · have h := nullValue_mono_below
      (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ)
      (fun r => bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ) Γ
      (fun r => ?_)
    · rw [nullValue_pattern_difference_eq_bot p q hqp] at h
      exact h.trans bot_le
    · apply le_inf (inf_le_right.trans inf_le_left)
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      have hp : (Γ ⊓ (bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ)) ⊓ E r ≤
          bitPattern (nameBits r) p :=
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hinside r)
      exact (le_inf hp (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans_eq
        inf_compl_eq_bot

end Scotts.Cohen.ProductCategoryIdeal

namespace Scotts.Cohen.ProductArithmeticGraphRegularity

open bSet Scotts.Forcing ProductAlgebra ProductRelativeAutomorphisms OpenReading
open ProductCategoryIdeal BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open Scotts.Arithmetic.SyntaxTrees
open scoped Flypitch

variable {I : Type} [Uncountable I]

local instance productCategoryRefinementTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

local notation "X₀" => (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
local notation "B₀" => CollapseCohen.Algebra I

theorem local_decision_refined_of_parameters {J : Type} [Countable J]
    (v : J → bSet B₀) (Γ : B₀)
    (hv : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (v j))
    (E : bSet B₀ → B₀) (hE : B_ext E)
    (hcov : ∀ (σ : leftFixer X₀ (Set I)) (Δ : B₀),
      (∀ j, Δ ≤ mapName σ.val (v j) =ᴮ v j) →
      ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r))
    (p : Condition ℕ) (hinside : ∀ r, Γ ⊓ E r ≤ bitPattern (nameBits r) p) :
    Γ ⊓ (nullValue E)ᶜ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      nullValue (fun r => bitPattern (nameBits r) q.val ⊓ (E r)ᶜ) :=
  local_decision_refine Γ p E hinside (local_decision_of_parameters v Γ hv E hE hcov)

theorem graphQuery_local_decision_refined (C : Code B₀) (F : bSet B₀) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet B₀) (Γ : B₀)
    (hC : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (fields C i))
    (hF : Γ ≤ ProductMemberDefinitions.definitionValue F)
    (hv : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (v i))
    (q : Condition ℕ)
    (hinside : ∀ r, Γ ⊓ graphQuery C F p v r ≤ bitPattern (nameBits r) q) :
    Γ ⊓ (nullValue (graphQuery C F p v))ᶜ ≤
      ⨆ t : {t : Condition ℕ // t.value ≤ q.value},
        nullValue (fun r => bitPattern (nameBits r) t.val ⊓ (graphQuery C F p v r)ᶜ) :=
  local_decision_refine Γ q _ hinside (graphQuery_local_decision C F p v Γ hC hF hv)

end Scotts.Cohen.ProductArithmeticGraphRegularity
end Mod_Scotts_Cohen_ProductCategoryRefinement

section Mod_Scotts_Cohen_ProductHereditaryFormula
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Literal formulas for product definability and its hereditary part

Both formulas retain the lifted collapse generic as an explicit free parameter.
The sole additional predicate is the original-ground predicate already present
in `GroundStructure.language`. Formula codes, ranks, finite ground assignments,
reals and transitive hereditary witnesses are genuinely quantified internally.
-/

open Fol bSet
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryFormula

open Scotts.Forcing GroundStructure ProductDefinitionCodes

section General

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Free context: object, fixed left parameter. -/
def definableFormula : bounded_formula language 2 := bd_ex decodingFormula

theorem definableFormula_realize (ℓ x : bSet β) :
    realize definableFormula (.cons x (.cons ℓ .nil)) =
      ⨆ q : bSet β, decodes ℓ q x := by
  unfold definableFormula realize
  erw [boolean_realize_bounded_formula_ex]
  exact iSup_congr (fun q => decodingFormula_realize ℓ q x)

/-- The generic hereditary construction keeps the fixed parameter in its
free context while quantifying its actual transitive-set witness. -/
def hereditaryFormula : bounded_formula language 2 :=
  GroundStructure.hereditaryFormula definableFormula

theorem hereditaryFormula_realize (ℓ x : bSet β) :
    realize hereditaryFormula (.cons x (.cons ℓ .nil)) =
      HereditaryPredicates.value (fun y => ⨆ q : bSet β, decodes ℓ q y) x := by
  rw [hereditaryFormula, GroundStructure.hereditaryFormula_realize]
  have h : GroundStructure.definitionValue definableFormula (.cons ℓ .nil) =
      fun y => ⨆ q : bSet β, decodes ℓ q y := by
    funext y
    exact definableFormula_realize ℓ y
  rw [h]

end General

section Product

variable {I : Type}

theorem product_definableFormula_realize (x : bSet (CollapseCohen.Algebra I)) :
    realize definableFormula (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) =
      ProductMemberDefinitions.definitionValue x := by
  rw [definableFormula_realize, ← definitionValue_eq_decodes]

theorem product_hereditaryFormula_realize (x : bSet (CollapseCohen.Algebra I)) :
    realize hereditaryFormula (.cons x (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) =
      ProductHereditary.hereditary x := by
  rw [hereditaryFormula_realize]
  have h : (fun y : bSet (CollapseCohen.Algebra I) =>
      ⨆ q : bSet (CollapseCohen.Algebra I), decodes (ProductSupportFilterCodes.leftGeneric I) q y) =
      ProductMemberDefinitions.definitionValue := by
    funext y
    exact (definitionValue_eq_decodes y).symm
  rw [h]
  rfl

end Product

end Scotts.Cohen.ProductHereditaryFormula
end Mod_Scotts_Cohen_ProductHereditaryFormula

section Mod_Scotts_Cohen_ProductSupportedGraphs
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual hereditary graphs from countable product parameters and local
covariance of their binary predicate. All conditions remain explicit. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductSupportedGraphs

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing

section Boolean

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem graphPredicate_covariance_below (σ : β ≃o β)
    (R : bSet β → bSet β → β) {Γ : β}
    (hcov : ∀ x y, Γ ⊓ R (mapName σ x) (mapName σ y) = Γ ⊓ σ (R x y))
    (z : bSet β) :
    Γ ⊓ BooleanRelations.graphPredicate R (mapName σ z) =
      Γ ⊓ σ (BooleanRelations.graphPredicate R z) := by
  unfold BooleanRelations.graphPredicate
  rw [← (nameEquiv σ).iSup_comp, map_iSup, inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro x
  rw [← (nameEquiv σ).iSup_comp, map_iSup, inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro y
  change Γ ⊓ ((mapName σ z =ᴮ pair (mapName σ x) (mapName σ y)) ⊓
    R (mapName σ x) (mapName σ y)) = _
  rw [← Expanded.mapName_pair, mapName_bv_eq, map_inf]
  exact ArithmeticTermSoundness.restricted_and rfl (hcov x y)

end Boolean

variable {I : Type} {J : Type} [Countable J]

theorem hereditary_graph_of_countable_parameters
    (A B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hA : Γ ≤ ProductHereditary.hereditary A)
    (hB : Γ ≤ ProductHereditary.hereditary B)
    (e : J → bSet (CollapseCohen.Algebra I))
    (he : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (e j))
    (R : bSet (CollapseCohen.Algebra I) → bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I)
    (hcov : ∀ σ : ProductRelativeAutomorphisms.fixer (CollapseCohen.collapseEmbedding I),
      σ.val Γ = Γ → (∀ j, Γ ≤ mapName σ.val (e j) =ᴮ e j) →
      ∀ x y, Γ ⊓ R (mapName σ.val x) (mapName σ.val y) = Γ ⊓ σ.val (R x y)) :
    Γ ≤ ProductHereditary.hereditary (BooleanRelations.graph A B R) := by
  apply ProductSupportedComprehension.hereditary_comprehend_of_countable_parameters
    e (prod A B) (BooleanRelations.graphPredicate R) (BooleanRelations.graphPredicate_ext R)
    (ProductHereditarySeparation.hereditary_prod A B hA hB) he
  intro σ hΓ _ hp z
  exact graphPredicate_covariance_below σ.val R (hcov σ hΓ hp) z

theorem hereditary_graph_of_countable_parameters_top
    (A B : bSet (CollapseCohen.Algebra I))
    (hA : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary A)
    (hB : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary B)
    (e : J → bSet (CollapseCohen.Algebra I))
    (he : ∀ j, (⊤ : CollapseCohen.Algebra I) ≤ ProductMemberDefinitions.definitionValue (e j))
    (R : bSet (CollapseCohen.Algebra I) → bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I)
    (hcov : ∀ σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I,
      (∀ j, (⊤ : CollapseCohen.Algebra I) ≤ mapName σ (e j) =ᴮ e j) →
      ∀ x y, R (mapName σ x) (mapName σ y) = σ (R x y)) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (BooleanRelations.graph A B R) := by
  apply hereditary_graph_of_countable_parameters A B hA hB e he R
  intro σ _ hp x y
  exact congrArg (⊤ ⊓ ·) (hcov σ.val hp x y)

end Scotts.Cohen.ProductSupportedGraphs
end Mod_Scotts_Cohen_ProductSupportedGraphs

section Mod_Scotts_Cohen_ProductUniformizationConull
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual conull uniformization for hereditary product relations, retaining
arbitrary forcing conditions. All reading, transport and graph-existence
premises are discharged at the final endpoint. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductUniformizationConull

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductAlgebra ProductCoordinateFactors ProductAllGenericTruth OpenReading
open ProductSupportFilterCodes ProductUniformizationWitnesses ProductUniformizationRecipes
open ProductUniformizationSelection ProductUniformizationGraph ProductUniformizationAssembly

variable {I : Type} [Uncountable I]

local instance productUniformizationConullTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem exists_graph_of_generic_readings
    (Y R : bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (hY : Γ ≤ ProductMemberDefinitions.definitionValue Y)
    (hR : Γ ≤ ProductHereditary.hereditary R)
    (W : Set (Witness I)) (hW : W.Countable) (T : Set I) (hT : T.Countable)
    (t : Set T) (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : T // i ∉ t})
    (b : W → ℕ → CollapseCohen.Algebra T)
    (hgeneric : ∀ x : bSet (CollapseCohen.Algebra I), (⊤ : CollapseCohen.Algebra I) ≤ x ⊆ᴮ omega →
      MeetsBaseDenseNames (baseHom (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T t) x → Γ ≤ ⨆ w : W,
        goodValue w.val.2.2.2 w.val.2.2.1 (leftGeneric I) Y R x
          (ProductUniformizationReading.read t ρ (baseHom (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T t) (b w) x)) :
    ∃ F : bSet (CollapseCohen.Algebra I), Γ ≤ uniformizingValue R F := by
  classical
  by_cases hΓ : Γ = ⊥
  · exact ⟨∅, hΓ.le.trans bot_le⟩
  obtain ⟨e₀, _, he₀⟩ := ProductFreshGenerics.exists_fresh_real
    (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T hT
  let c : bSet (CollapseCohen.Algebra I) := realName (fun n => rightHom (coordinateBit (e₀ n)))
  have hc : (⊤ : CollapseCohen.Algebra I) ≤ c ⊆ᴮ omega := realName_subset_omega _
  have hg (x : bSet (CollapseCohen.Algebra I)) (hx : MeetsBaseDenseNames (embedding (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T) x) :
      MeetsBaseDenseNames (baseHom (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T t) x :=
    (baseGenericValue_top_iff _ _).mp (((baseGenericValue_top_iff _ _).mpr hx).trans
      (baseGenericValue_comp_le (embedding (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) t) (embedding (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T) x))
  have hWne : W.Nonempty := by
    by_contra h
    have he : W = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hz := hgeneric c hc (hg c he₀)
    subst W
    simp only [iSup_of_empty] at hz
    exact hΓ (bot_unique hz)
  obtain ⟨e, he⟩ := hW.exists_surjective hWne
  let ns : ℕ → ℕ := fun k => (e k).val.2.1
  let φ : ∀ k, bounded_formula L_ZFC (ns k + 2) := fun k => (e k).val.2.2.2
  let p : ∀ k, DVec PSet (ns k) := fun k => (e k).val.2.2.1
  let O : ℕ → ℕ → bSet (CollapseCohen.Algebra I) := fun k m =>
    homName (baseHom (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T t) (ProductUniformizationReading.tables t ρ (b (e k)) m)
  let F := graph ns φ p O Y R
  have hFH : Γ ≤ ProductHereditary.hereditary F := graph_hereditary ns φ p O Y R hY hR
    (fun k m => le_top.trans (base_name_definitionValue T hT t
      (ProductUniformizationReading.tables t ρ (b (e k)) m)))
  have hcover (x : bSet (CollapseCohen.Algebra I)) (hx : (⊤ : CollapseCohen.Algebra I) ≤ x ⊆ᴮ omega)
      (hxg : MeetsBaseDenseNames (baseHom (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T t) x) :
      Γ ≤ ⨆ k, goodValue (φ k) (p k) (leftGeneric I) Y R x (readTable (O k) x) := by
    apply (hgeneric x hx hxg).trans
    apply iSup_le
    intro w
    obtain ⟨k, rfl⟩ := he w
    exact le_iSup_of_le k le_rfl
  have hnull : Γ ≤ ProductCategoryIdeal.nullValue (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun x => (⨆ y : bSet (CollapseCohen.Algebra I), pair x y ∈ᴮ F)ᶜ) := by
    apply le_trans ?_ (ProductCategoryIdeal.nullOverValue_le_nullValue (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T hT _)
    apply le_nullOverValue_of_top_tests (embedding (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) T) _
      (B_ext_neg (h := B_ext_iSup (h := fun _ => B_ext_pair_mem_left))) c hc he₀ Γ
    intro x hx hxg
    rw [compl_compl]
    change Γ ≤ ⨆ y : bSet (CollapseCohen.Algebra I), pair x y ∈ᴮ graph ns φ p O Y R
    rw [graph_domain]
    exact le_inf (le_top.trans hx) (hcover x hx (hg x hxg))
  exact ⟨F, le_inf (le_inf (le_inf hFH (le_top.trans (graph_functional ns φ p O Y R)))
    (le_top.trans (graph_subset ns φ p O Y R))) hnull⟩

/-- A genuine hereditary graph uniformizes the actual relation on a conull
set of real inputs below the entire original condition. -/
theorem exists_conull_uniformization
    (Y R : bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (hY : Γ ≤ ProductHereditary.hereditary Y)
    (hR : Γ ≤ ProductHereditary.hereditary R)
    (ht : Γ ≤ ⨅ x : bSet (CollapseCohen.Algebra I), imp (x ⊆ᴮ omega)
      (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair x y ∈ᴮ R))) :
    ∃ F : bSet (CollapseCohen.Algebra I),
      Γ ≤ ProductHereditary.hereditary F ∧ Γ ≤ is_func F ∧ Γ ≤ F ⊆ᴮ R ∧
      Γ ≤ ProductCategoryIdeal.nullValue (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
        (fun x => (⨆ y : bSet (CollapseCohen.Algebra I), pair x y ∈ᴮ F)ᶜ) := by
  apply exists_graph_of_left_local R Γ
  intro a ha
  obtain ⟨d, hd, hda, W, hW, T, hT, t, ρ, b, hb⟩ :=
    ProductUniformizationGenericWitnesses.exists_local_generic_witness_readings Y R Γ hY hR ht a ha
  obtain ⟨F, hF⟩ := exists_graph_of_generic_readings Y R
    (CollapseCohen.collapseEmbedding I d ⊓ Γ)
    (inf_le_right.trans (hY.trans (ProductHereditary.hereditary_le_definitionValue Y)))
    (inf_le_right.trans hR) W hW T hT t ρ b hb
  exact ⟨d, hd, hda, F, hF⟩

end Scotts.Cohen.ProductUniformizationConull
end Mod_Scotts_Cohen_ProductUniformizationConull

section Mod_Scotts_Cohen_ProductArithmeticLowerRegularity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Product category regularity of the actual lower-bound queries

Conditional definability of the five arithmetic fields and the graph
parameters supplies the local readings. The halving comparison retains its
actual existential graph outputs and guarded order predicate throughout.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductArithmeticLowerRegularity

open Scotts.Forcing BooleanArithmeticTruth BooleanArithmeticCodeCongruence
open BooleanArithmeticAutomorphisms ArithmeticLowerQueriesLocality
open ProductArithmeticGraphRegularity ProductCategoryIdeal ArithmeticLowerQueries OpenReading

variable {I : Type} [Uncountable I]

local instance productArithmeticLowerRegularityTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

local notation "B₀" => CollapseCohen.Algebra I

/-- Actual lower levels admit a deciding subcylinder on every positive
region, with every definition hypothesis retained only on `Γ`. -/
theorem level_local_decision (C : Code B₀) (h a : bSet B₀) (p : Condition ℕ) (Γ : B₀)
    (hC : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (fields C i))
    (hh : Γ ≤ ProductMemberDefinitions.definitionValue h)
    (ha : Γ ≤ ProductMemberDefinitions.definitionValue a) :
    Γ ⊓ (nullValue (level C h p a))ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (level C h p a r)ᶜ) := by
  apply local_decision_of_parameters (parameters C h ![a]) Γ
    (parameters_definable C h ![a] Γ hC hh (fun i => by fin_cases i; exact ha))
    (level C h p a) (level_ext C h p a)
  intro σ Δ hp r
  exact level_covariance_below σ.val C h a Δ
    ⟨hp (.inl 0), hp (.inl 1), hp (.inl 2), hp (.inl 3), hp (.inl 4)⟩
    (hp (.inr none)) (hp (.inr (some 0))) p r

/-- The genuine halving comparison satisfies product null-section KU.
No external choice of a smaller arithmetic value is substituted for its graph. -/
theorem comparison_null_of_null_sections (C : Code B₀) (h D : bSet B₀)
    (p : Condition ℕ) (Γ : B₀)
    (hC : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (fields C i))
    (hh : Γ ≤ ProductMemberDefinitions.definitionValue h)
    (hD : Γ ≤ ProductMemberDefinitions.definitionValue D)
    (hsections : ∀ x : bSet B₀, (⊤ : B₀) ≤ x ⊆ᴮ omega →
      Γ ≤ nullValue (comparison C h D p x)) :
    Γ ≤ nullValue (ProductRealPairGenerics.pairPredicate (comparison C h D p)) := by
  apply null_of_null_sections_of_parameters (parameters C h ![D]) Γ
    (parameters_definable C h ![D] Γ hC hh (fun i => by fin_cases i; exact hD))
    (comparison C h D p) (comparison_ext_left C h D p) (comparison_ext_right C h D p)
    _ hsections
  intro σ Δ hp r t
  exact comparison_covariance_below σ.val C h D Δ
    ⟨hp (.inl 0), hp (.inl 1), hp (.inl 2), hp (.inl 3), hp (.inl 4)⟩
    (hp (.inr none)) (hp (.inr (some 0))) p r t

theorem level_local_decision_of_hereditary (C : Code B₀) (h a : bSet B₀)
    (p : Condition ℕ) (Γ : B₀)
    (hC : ∀ i, Γ ≤ ProductHereditary.hereditary (fields C i))
    (hh : Γ ≤ ProductHereditary.hereditary h)
    (ha : Γ ≤ ProductHereditary.hereditary a) :
    Γ ⊓ (nullValue (level C h p a))ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (level C h p a r)ᶜ) :=
  level_local_decision C h a p Γ
    (fun i => (hC i).trans (ProductHereditary.hereditary_le_definitionValue _))
    (hh.trans (ProductHereditary.hereditary_le_definitionValue _))
    (ha.trans (ProductHereditary.hereditary_le_definitionValue _))

theorem comparison_null_of_null_sections_of_hereditary (C : Code B₀) (h D : bSet B₀)
    (p : Condition ℕ) (Γ : B₀)
    (hC : ∀ i, Γ ≤ ProductHereditary.hereditary (fields C i))
    (hh : Γ ≤ ProductHereditary.hereditary h)
    (hD : Γ ≤ ProductHereditary.hereditary D)
    (hsections : ∀ x : bSet B₀, (⊤ : B₀) ≤ x ⊆ᴮ omega →
      Γ ≤ nullValue (comparison C h D p x)) :
    Γ ≤ nullValue (ProductRealPairGenerics.pairPredicate (comparison C h D p)) :=
  comparison_null_of_null_sections C h D p Γ
    (fun i => (hC i).trans (ProductHereditary.hereditary_le_definitionValue _))
    (hh.trans (ProductHereditary.hereditary_le_definitionValue _))
    (hD.trans (ProductHereditary.hereditary_le_definitionValue _)) hsections

end Scotts.Cohen.ProductArithmeticLowerRegularity
end Mod_Scotts_Cohen_ProductArithmeticLowerRegularity

section Mod_Scotts_Forcing_BooleanPrefixBitQuery
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Prefix comparisons imply comparisons of bit queries even for partial
function graphs. The prefix query itself supplies both output witnesses. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanPrefixBitQuery

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance BooleanOrderTypes
open BooleanPowerTwoPositions BooleanInitialAgreement BooleanPrefixRelation
open BooleanPrefixComparison BooleanPrefixGraphQuery BooleanBitAt
open ArithmeticTermSoundness ArithmeticFormulaSoundness

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Query the digit of the graph output at the specified power position. -/
noncomputable def bitQuery (C : Code β) (F m r : bSet β) : β :=
  graphQuery C F (bitAt (1 : Fin 2) 0) ![m] r

theorem bitQuery_eq_bit {C : Code β} {F m r a : bSet β} {Δ : β}
    (hF : Δ ≤ is_func F) (ha : Δ ≤ pair r a ∈ᴮ F)
    (hm : Δ ≤ m ∈ᴮ C.domain) (ham : Δ ≤ a ∈ᴮ C.domain) :
    Δ ⊓ bitQuery C F m r = Δ ⊓ bit C a m := by
  have he := graphQuery_eq_formulaTruth C F (bitAt (1 : Fin 2) 0) ![m] r a hF ha
    (by intro i; fin_cases i; exact hm) ham
  rw [bitAt_truth] at he
  exact he

theorem bitRelation_eq_at_outputs {C : Code β} {F m r s a b : bSet β} {Δ : β}
    (agree : Bool) (hF : Δ ≤ is_func F)
    (ha : Δ ≤ pair r a ∈ᴮ F) (hb : Δ ≤ pair s b ∈ᴮ F)
    (hm : Δ ≤ m ∈ᴮ C.domain)
    (ham : Δ ≤ a ∈ᴮ C.domain) (hbm : Δ ≤ b ∈ᴮ C.domain) :
    Δ ⊓ (if agree then _root_.biimp (bitQuery C F m r) (bitQuery C F m s)
      else (_root_.biimp (bitQuery C F m r) (bitQuery C F m s))ᶜ) =
        Δ ⊓ relation agree C a b m := by
  have hqa := bitQuery_eq_bit hF ha hm ham
  have hqb := bitQuery_eq_bit hF hb hm hbm
  have he := restricted_and (restricted_imp hqa hqb) (restricted_imp hqb hqa)
  cases agree
  · exact complement_restricted he
  · exact he

/-- A prefix query already witnesses its two output codes. No totality of
the graph, or prior choices of output names, are required. -/
theorem prefix_le_bitRelation {C : Code β} {F cutoff H m r s : bSet β} {Δ : β}
    (agree : Bool) (hF : Δ ≤ is_func F)
    (hm : Δ ≤ m ∈ᴮ C.domain) (hpow : Δ ≤ power C m)
    (hcut : Δ ≤ less C cutoff m) (hbound : Δ ≤ less C m H) :
    Δ ⊓ binaryGraphQuery C F (prefixTree agree) ![cutoff, H] r s ≤
      (if agree then _root_.biimp (bitQuery C F m r) (bitQuery C F m s)
      else (_root_.biimp (bitQuery C F m r) (bitQuery C F m s))ᶜ) := by
  unfold binaryGraphQuery graphQuery
  rw [inf_iSup_eq]
  apply iSup_le
  intro a
  rw [← inf_assoc, inf_iSup_eq]
  apply iSup_le
  intro b
  rw [guarded_prefix_eq]
  let Θ := (Δ ⊓ (pair r a ∈ᴮ F)) ⊓
    ((pair s b ∈ᴮ F) ⊓ (tupleMember C ![cutoff, H, a, b] ⊓ prefixValue agree C cutoff H a b))
  have hΘ : Θ ≤ Δ := inf_le_left.trans inf_le_left
  have ha : Θ ≤ pair r a ∈ᴮ F := inf_le_left.trans inf_le_right
  have hb : Θ ≤ pair s b ∈ᴮ F := inf_le_right.trans inf_le_left
  have ht : Θ ≤ tupleMember C ![cutoff, H, a, b] :=
    inf_le_right.trans (inf_le_right.trans inf_le_left)
  have ham : Θ ≤ a ∈ᴮ C.domain := ht.trans (iInf_le _ (2 : Fin 4))
  have hbm : Θ ≤ b ∈ᴮ C.domain := ht.trans (iInf_le _ (3 : Fin 4))
  have hp : Θ ≤ prefixValue agree C cutoff H a b :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  have hr : Θ ≤ relation agree C a b m :=
    prefix_elim hp (hΘ.trans hm) (hΘ.trans hpow) (hΘ.trans hcut) (hΘ.trans hbound)
  have he := bitRelation_eq_at_outputs agree (hΘ.trans hF) ha hb (hΘ.trans hm) ham hbm
  exact ((le_inf le_rfl hr).trans_eq he.symm).trans inf_le_right

end Scotts.Forcing.BooleanPrefixBitQuery
end Mod_Scotts_Forcing_BooleanPrefixBitQuery

section Mod_Scotts_Cohen_ProductBooleanBitConstancy
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Conditional bit constancy and finite-flip covers for actual product
nullity. Refinements are ground conditions ordered by their Boolean values;
no old Cohen-name subpattern type or top-only support assumption is used. -/

namespace Scotts.Cohen.ProductBooleanBitConstancy

set_option backward.isDefEq.respectTransparency false

open Set bSet Lattice Scotts.Forcing OpenReading Flypitch Flypitch.RegularOpens
open ProductAlgebra ProductCategoryIdeal
open scoped Flypitch

section GeneralProduct

variable {I X : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]

/-- The two bit values cover every retained condition. Local decisions for
the two restricted predicates give a countable cover by ground subcylinders. -/
theorem local_bit_constancy_of_decision
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ : ProductAlgebra.Algebra X (Set I))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (p : Condition ℕ)
    (hdecision : ∀ k : Bool,
      Γ ⊓ (nullValue (fun r => bitPattern (nameBits r) p ⊓ bitChoice k (E r)))ᶜ ≤
        ⨆ q : Condition ℕ, nullValue (fun r => bitPattern (nameBits r) q ⊓
          (bitPattern (nameBits r) p ⊓ bitChoice k (E r))ᶜ)) :
    Γ ≤ ⨆ k : Bool, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      nullValue (fun r => bitPattern (nameBits r) q.val ⊓ (bitChoice k (E r))ᶜ) := by
  let L := fun k r => bitPattern (nameBits r) p ⊓ bitChoice k (E r)
  have hcover : (fun r => L false r ⊔ L true r) = fun r => bitPattern (nameBits r) p := by
    funext r
    dsimp only [L, bitChoice]
    simp only [Bool.false_eq_true, ite_false, ite_true, ← inf_sup_left,
      compl_sup_eq_top, inf_top_eq]
  have hnull : nullValue (L false) ⊓ nullValue (L true) = ⊥ := by
    rw [← nullValue_sup hD, hcover, nullValue_pattern_eq_bot]
  have htop : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤
      ⨆ k : Bool, (nullValue (L k))ᶜ := by
    calc
      ⊤ = (nullValue (L false) ⊓ nullValue (L true))ᶜ := by rw [hnull, compl_bot]
      _ = (nullValue (L false))ᶜ ⊔ (nullValue (L true))ᶜ := compl_inf
      _ ≤ _ := sup_le (le_iSup (fun k : Bool => (nullValue (L k))ᶜ) false)
        (le_iSup (fun k : Bool => (nullValue (L k))ᶜ) true)
  apply (le_inf le_rfl (le_top.trans htop) : Γ ≤ Γ ⊓ ⨆ k : Bool, (nullValue (L k))ᶜ).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro k
  apply le_iSup_of_le k
  have hlocal := local_decision_refine Γ p (L k)
    (fun _ => inf_le_right.trans inf_le_left) (hdecision k)
  apply hlocal.trans
  apply iSup_mono
  intro q
  exact nullValue_antitone (fun r =>
    inf_le_inf_left _ (compl_le_compl (show L k r ≤ bitChoice k (E r) from inf_le_right)))

theorem local_bit_agreement_of_decision
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ : ProductAlgebra.Algebra X (Set I))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (p : Condition ℕ)
    (hdecision : ∀ k : Bool,
      Γ ⊓ (nullValue (fun r => bitPattern (nameBits r) p ⊓ bitChoice k (E r)))ᶜ ≤
        ⨆ q : Condition ℕ, nullValue (fun r => bitPattern (nameBits r) q ⊓
          (bitPattern (nameBits r) p ⊓ bitChoice k (E r))ᶜ)) :
    Γ ≤ ⨆ k : Bool, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      nullValue (fun r => bitPattern (nameBits r) q.val ⊓
        (_root_.biimp (E r) (if k then ⊤ else ⊥))ᶜ) := by
  simpa only [bitChoice_agreement] using local_bit_constancy_of_decision hD Γ E p hdecision

end GeneralProduct

section CollapseProduct

variable {I : Type} [Uncountable I] {J : Type} [Countable J]

local instance productBooleanBitConstancyTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

local notation "X₀" => (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
local notation "B₀" => CollapseCohen.Algebra I

/-- Countably many genuinely product-definable parameters discharge the
decision premises. Their covariance is required on the actual local cut. -/
theorem local_bit_constancy_of_parameters
    (v : J → bSet B₀) (Γ : B₀)
    (hv : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (v j))
    (E : bSet B₀ → B₀) (hE : B_ext E)
    (hcov : ∀ (σ : ProductRelativeAutomorphisms.leftFixer X₀ (Set I)) (Δ : B₀),
      (∀ j, Δ ≤ mapName σ.val (v j) =ᴮ v j) →
      ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r))
    (p : Condition ℕ) :
    Γ ≤ ⨆ k : Bool, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      nullValue (fun r => bitPattern (nameBits r) q.val ⊓ (bitChoice k (E r))ᶜ) := by
  apply local_bit_constancy_of_decision Flypitch.principalOpens_denseOmegaClosed Γ E p
  intro k
  let L := fun r => bitPattern (nameBits r) p ⊓ bitChoice k (E r)
  have hLE : B_ext L := by
    apply B_ext_inf (bitPattern_ext_real p)
    cases k
    · exact B_ext_neg (h := hE)
    · exact hE
  apply ProductArithmeticGraphRegularity.local_decision_of_parameters v Γ hv L hLE
  intro σ Δ hp r
  dsimp only [L]
  rw [bitPattern_mapName, map_inf]
  apply ArithmeticTermSoundness.restricted_and rfl
  cases k
  · simpa only [bitChoice, Bool.false_eq_true, ite_false, map_compl', imp, sup_bot_eq] using
      (ArithmeticFormulaSoundness.restricted_imp (hcov σ Δ hp r)
        (rfl : Δ ⊓ (⊥ : B₀) = Δ ⊓ ⊥))
  · exact hcov σ Δ hp r

theorem local_bit_agreement_of_parameters
    (v : J → bSet B₀) (Γ : B₀)
    (hv : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (v j))
    (E : bSet B₀ → B₀) (hE : B_ext E)
    (hcov : ∀ (σ : ProductRelativeAutomorphisms.leftFixer X₀ (Set I)) (Δ : B₀),
      (∀ j, Δ ≤ mapName σ.val (v j) =ᴮ v j) →
      ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r))
    (p : Condition ℕ) :
    Γ ≤ ⨆ k : Bool, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      nullValue (fun r => bitPattern (nameBits r) q.val ⊓
        (_root_.biimp (E r) (if k then ⊤ else ⊥))ᶜ) := by
  simpa only [bitChoice_agreement] using local_bit_constancy_of_parameters v Γ hv E hE hcov p

theorem local_infiniteFlip_bit_agreement_of_parameters
    (v : J → bSet B₀) (Γ : B₀)
    (hv : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (v j))
    (b : bSet B₀ → B₀) (hb : B_ext b)
    (hcov : ∀ (σ : ProductRelativeAutomorphisms.leftFixer X₀ (Set I)) (Δ : B₀),
      (∀ j, Δ ≤ mapName σ.val (v j) =ᴮ v j) →
      ∀ r, Δ ⊓ b (mapName σ.val r) = Δ ⊓ σ.val (b r))
    (p : Condition ℕ) :
    Γ ≤ ⨆ k : Bool, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      nullValue (fun r => bitPattern (nameBits r) q.val ⊓
        (_root_.biimp (b (infiniteFlipName r)) (if k then ⊤ else ⊥))ᶜ) :=
  local_bit_agreement_of_parameters v Γ hv (fun r => b (infiniteFlipName r))
    (infiniteFlip_predicate_ext b hb) (fun σ Δ hp r => by
      rw [infiniteFlipName_covariance]
      exact hcov σ Δ hp _) p

/-- Infinite-flip disagreement is covered by finite-flip disagreement on
ground refinements, using only the same conditional parameter assumptions. -/
theorem finiteFlip_null_cover_of_parameters
    (v : J → bSet B₀) (Γ : B₀)
    (hv : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (v j))
    (b : bSet B₀ → B₀) (hb : B_ext b)
    (hcov : ∀ (σ : ProductRelativeAutomorphisms.leftFixer X₀ (Set I)) (Δ : B₀),
      (∀ j, Δ ≤ mapName σ.val (v j) =ᴮ v j) →
      ∀ r, Δ ⊓ b (mapName σ.val r) = Δ ⊓ σ.val (b r))
    (p : Condition ℕ) :
    Γ ⊓ nullValue (fun r => bitPattern (nameBits r) p ⊓
      _root_.biimp (b (infiniteFlipName r)) (b r)) ≤
      ⨆ n : ℕ, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
        nullValue (fun r => bitPattern (nameBits r) q.val ⊓
          _root_.biimp (b (finiteFlipName n r)) (b r)) := by
  let D := nullValue (fun r => bitPattern (nameBits r) p ⊓
    _root_.biimp (b (infiniteFlipName r)) (b r))
  have hc := local_infiniteFlip_bit_agreement_of_parameters v Γ hv b hb hcov p
  change Γ ⊓ D ≤ _
  apply (le_inf le_rfl (inf_le_left.trans hc)).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro k
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  let Δ := (Γ ⊓ D) ⊓ nullValue (fun r => bitPattern (nameBits r) q.val ⊓
    (_root_.biimp (b (infiniteFlipName r)) (if k then ⊤ else ⊥))ᶜ)
  obtain ⟨n, hn⟩ := ProductBooleanFlipCoverCore.exists_finiteFlip_agreement_null
    Flypitch.principalOpens_denseOmegaClosed Δ (if k then ⊤ else ⊥) b
    (fun r => bitPattern (nameBits r) p) hb q.val
    (fun r => inf_le_right.trans
      (bitPattern_mono_of_value_le p q.val q.property (nameBits r)))
    inf_le_right (inf_le_left.trans inf_le_right)
  exact hn.trans (le_iSup_of_le n (le_iSup_of_le q le_rfl))

end CollapseProduct

end Scotts.Cohen.ProductBooleanBitConstancy
end Mod_Scotts_Cohen_ProductBooleanBitConstancy

section Mod_Scotts_Cohen_ProductBooleanCategoryFinalSegments
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Product-category final segments and the saturation contradiction

Nullity of bounded agreement defines actual Boolean final segments. Product
cylinder positivity and finite union laws turn local conull agreement into
properness. The generic Boolean saturation theorem then excludes a countable
cover by these segments. All arithmetic names, saturation, and the elementary
map are ambient; no hereditary-model interpretation is assumed.
-/

namespace Scotts.Cohen.ProductBooleanCategoryFinalSegments

open Set bSet Lattice Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCategoryIdeal OpenReading
open scoped Flypitch

/-- The refinement relation is ground finite-cylinder containment, with no
quantification over names in a different forcing universe. -/
abbrev Subpattern (p : Condition ℕ) := {q : Condition ℕ // q.value ≤ p.value}

variable {I X : Type} [TopologicalSpace X] [Nonempty X]

noncomputable def categoryFinalSegment
    (A : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (P : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (p : Condition ℕ) (d : bSet (ProductAlgebra.Algebra X (Set I))) :
    ProductAlgebra.Algebra X (Set I) :=
  A d ⊓ nullValue (fun r => bitPattern (nameBits r) p ⊓ P d r)

theorem categoryFinalSegment_ext
    (A : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (P : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hA : B_ext A) (hP : ∀ r, B_ext (fun d => P d r)) (p : Condition ℕ) :
    B_ext (categoryFinalSegment A P p) :=
  B_ext_inf hA (nullValue_parameter_ext _ (fun r => B_ext_inf B_ext_const (hP r)))

theorem categoryFinalSegment_final
    (Γ : ProductAlgebra.Algebra X (Set I))
    (A : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (P : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (lt : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (p : Condition ℕ)
    (hmono : ∀ c d r, (((Γ ⊓ A c) ⊓ A d) ⊓ (lt c d)ᶜ) ⊓ P c r ≤ P d r)
    (c d : bSet (ProductAlgebra.Algebra X (Set I))) :
    (Γ ⊓ A c) ⊓ (A d ⊓ categoryFinalSegment A P p d) ≤
      lt c d ⊔ categoryFinalSegment A P p c := by
  have h : (Γ ⊓ A c) ⊓ (A d ⊓ categoryFinalSegment A P p d) ≤
      imp (lt c d)ᶜ (categoryFinalSegment A P p c) := by
    rw [← _root_.deduction]
    apply le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
    let Δ := ((Γ ⊓ A c) ⊓ A d) ⊓ (lt c d)ᶜ
    let Θ := ((Γ ⊓ A c) ⊓ (A d ⊓ categoryFinalSegment A P p d)) ⊓ (lt c d)ᶜ
    have hΔ : Θ ≤ Δ := le_inf (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_left.trans (inf_le_right.trans inf_le_left))) inf_le_right
    have hn : Θ ≤ nullValue (fun r => bitPattern (nameBits r) p ⊓ P d r) :=
      inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
    have ht := nullValue_mono_below
      (fun r => bitPattern (nameBits r) p ⊓ P d r)
      (fun r => bitPattern (nameBits r) p ⊓ P c r) Δ (fun r =>
        le_inf (inf_le_right.trans inf_le_left)
          ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hmono c d r)))
    exact (le_inf hΔ hn).trans ht
  simpa only [imp, compl_compl] using h

variable [Uncountable I]

theorem categoryFinalSegment_proper
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ : ProductAlgebra.Algebra X (Set I))
    (A : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (P : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (p : Condition ℕ)
    (hlocal : Γ ≤ ⨆ d : bSet (ProductAlgebra.Algebra X (Set I)), A d ⊓ ⨆ q : Subpattern p,
      nullValue (fun r => bitPattern (nameBits r) q.val ⊓ (P d r)ᶜ)) :
    Γ ≤ ⨆ d : bSet (ProductAlgebra.Algebra X (Set I)), A d ⊓ (categoryFinalSegment A P p d)ᶜ := by
  apply hlocal.trans
  apply iSup_mono
  intro d
  apply inf_le_inf_left
  apply iSup_le
  intro q
  have hp := ProductCategoryIdeal.positive_of_local_conull_value
    (I := I) (X := X) hD (⊤ : ProductAlgebra.Algebra X (Set I))
    (fun r => bitPattern (nameBits r) p) (fun r => bitPattern (nameBits r) q.val)
    (P d) (fun r => (top_inf_eq _).le.trans
      (bitPattern_mono_of_value_le p q.val q.property (nameBits r)))
  rw [ProductCategoryIdeal.nullValue_pattern_eq_bot, compl_bot, top_inf_eq, top_inf_eq] at hp
  exact hp.trans (compl_le_compl (show categoryFinalSegment A P p d ≤
    nullValue (fun r => bitPattern (nameBits r) p ⊓ P d r) from inf_le_right))

open BooleanArithmeticTruth BooleanOrderTypes ElementaryMapExtraction

/-- Only antitonicity, finite-flip local bounds and the infinite-flip cover
remain as inputs. The category-to-saturation contradiction is proved over
the actual product algebra and preserves the original natural-image map. -/
theorem saturated_category_final_cover_obstruction
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    {C : Code (ProductAlgebra.Algebra X (Set I))}
    {f : bSet (ProductAlgebra.Algebra X (Set I))} {Γ : ProductAlgebra.Algebra X (Set I)}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (P : ℕ → bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hP : ∀ n r, B_ext (fun d => P n d r))
    (hmono : ∀ n c d r,
      (((Γ ⊓ BooleanPowerTwoPositions.position C (naturalImage C f hf) c) ⊓
        BooleanPowerTwoPositions.position C (naturalImage C f hf) d) ⊓ (less C c d)ᶜ) ⊓
          P n c r ≤ P n d r)
    (hfinite : ∀ n p, Γ ≤ ⨆ d : bSet (ProductAlgebra.Algebra X (Set I)),
      BooleanPowerTwoPositions.position C (naturalImage C f hf) d ⊓ ⨆ q : Subpattern p,
        nullValue (fun r => bitPattern (nameBits r) q.val ⊓ (P n d r)ᶜ))
    (hcover : ∀ d, Γ ⊓ BooleanPowerTwoPositions.position C (naturalImage C f hf) d ≤
      ⨆ n : ℕ, ⨆ p : Condition ℕ,
        nullValue (fun r => bitPattern (nameBits r) p ⊓ P n d r)) :
    Γ ≤ ⊥ := by
  letI : Countable (Condition ℕ) :=
    Function.Injective.countable (f := fun q : Condition ℕ => (q.positive, q.negative))
      (by intro p q h; cases p; cases q; cases h; rfl)
  let A := BooleanPowerTwoPositions.position C (naturalImage C f hf)
  let F := fun k : ℕ × Condition ℕ => categoryFinalSegment A (P k.1) k.2
  apply no_countable_proper_final_cover hf hsat F
    (fun k => categoryFinalSegment_ext A (P k.1)
      (BooleanPowerTwoPositions.position_ext C (naturalImage C f hf)) (hP k.1) k.2)
  · intro k
    exact categoryFinalSegment_proper hD Γ A (P k.1) k.2 (hfinite k.1 k.2)
  · intro d
    apply (le_inf inf_le_right (hcover d)).trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro n
    rw [inf_iSup_eq]
    apply iSup_le
    intro p
    exact le_iSup_of_le (n, p) le_rfl
  · intro k c d
    exact categoryFinalSegment_final Γ A (P k.1) (less C) k.2 (hmono k.1) c d

end Scotts.Cohen.ProductBooleanCategoryFinalSegments
end Mod_Scotts_Cohen_ProductBooleanCategoryFinalSegments

section Mod_Scotts_Cohen_ProductBooleanLocalBounds
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Conditional product category local bounds

The comparison argument takes Kuratowski--Ulam only on conditions below the
original hypothesis. Positive levels are refined to genuine ground finite
cylinders, retaining the original null exceptional set. Dense countable
closure of the left algebra supplies finite union laws; no product CCC or
global support of a Boolean condition is assumed.
-/

namespace Scotts.Cohen.ProductBooleanLocalBounds

open Set bSet Lattice Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductCategoryIdeal OpenReading
open scoped Flypitch

variable {I X : Type} [TopologicalSpace X] [Nonempty X]

/-- If all admissible upper levels were null below `Γ`, the two comparison
orientations and conditional KU would make the comparison square null. -/
theorem positive_upper_level_value {K : Sort*}
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ : ProductAlgebra.Algebra X (Set I))
    (U : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (A : K → ProductAlgebra.Algebra X (Set I))
    (L : K → bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (Q : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hsection : ∀ x, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega →
      ∃ a, ∀ y, Γ ⊓ Q x y ≤ A a ⊓ L a y)
    (hcover : ∀ x y, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega →
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ y ⊆ᴮ omega →
      Γ ⊓ (U x ⊓ U y) ≤ Q x y ⊔ Q y x)
    (hku : ∀ Δ : ProductAlgebra.Algebra X (Set I), Δ ≤ Γ →
      (∀ x, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega → Δ ≤ nullValue (Q x)) →
      Δ ≤ nullValue (ProductRealPairGenerics.pairPredicate Q))
    (hswap : Γ ⊓ nullValue (ProductRealPairGenerics.pairPredicate Q) ≤
      nullValue (ProductRealPairGenerics.pairPredicate (fun x y => Q y x))) :
    Γ ⊓ (nullValue (ProductRealPairGenerics.pairPredicate (fun x y => U x ⊓ U y)))ᶜ ≤
      ⨆ a, A a ⊓ (nullValue (L a))ᶜ := by
  let S := ⨆ a, A a ⊓ (nullValue (L a))ᶜ
  let Δ := Γ ⊓ Sᶜ
  have hlevels (a : K) : Δ ≤ imp (A a) (nullValue (L a)) := by
    have h : Δ ≤ (A a ⊓ (nullValue (L a))ᶜ)ᶜ :=
      inf_le_right.trans (compl_le_compl (le_iSup (fun a => A a ⊓ (nullValue (L a))ᶜ) a))
    simpa only [imp, compl_inf, compl_compl] using h
  have hsections : ∀ x, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega →
      Δ ≤ nullValue (Q x) := by
    intro x hx
    obtain ⟨a, ha⟩ := hsection x hx
    have hn : Δ ≤ nullValue (fun y => A a ⊓ L a y) := by
      rw [nullValue_const_inf]
      exact hlevels a
    exact (le_inf le_rfl hn).trans
      (nullValue_mono_below (fun y => A a ⊓ L a y) (Q x) Δ
        (fun y => (inf_le_inf_right _ (show Δ ≤ Γ from inf_le_left)).trans (ha y)))
  have hQ := hku Δ inf_le_left hsections
  have hboth : Δ ≤ nullValue (fun z => ProductRealPairGenerics.pairPredicate Q z ⊔
      ProductRealPairGenerics.pairPredicate (fun x y => Q y x) z) := by
    rw [nullValue_sup hD]
    exact le_inf hQ ((le_inf (show Δ ≤ Γ from inf_le_left) hQ).trans hswap)
  have hsquare : Δ ≤ nullValue (ProductRealPairGenerics.pairPredicate (fun x y => U x ⊓ U y)) :=
    (le_inf (show Δ ≤ Γ from inf_le_left) hboth).trans
      (nullValue_mono_below _ _ Γ (fun z =>
        hcover _ _ (realPairRow_real false z) (realPairRow_real true z)))
  change Γ ⊓ (nullValue (ProductRealPairGenerics.pairPredicate (fun x y => U x ⊓ U y)))ᶜ ≤ S
  rw [← compl_compl S]
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have hn : (Γ ⊓ (nullValue (ProductRealPairGenerics.pairPredicate (fun x y => U x ⊓ U y)))ᶜ) ⊓
      Sᶜ ≤ nullValue (ProductRealPairGenerics.pairPredicate (fun x y => U x ⊓ U y)) :=
    (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hsquare
  exact (le_inf hn (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot

/-- Conditional category decision gives a local bound with its original null
exceptional set retained. No unconditioned decision premise is used. -/
theorem local_bound_of_positive_levels {K : Sort*}
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ : ProductAlgebra.Algebra X (Set I)) (A : K → ProductAlgebra.Algebra X (Set I))
    (L B : K → bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (G : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hdecision : ∀ a, Γ ⊓ (nullValue (L a))ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (L a r)ᶜ))
    (hgood : Γ ≤ nullValue G)
    (hbad : ∀ a r, Γ ⊓ B a r ≤ (L a r)ᶜ ⊔ G r) :
    Γ ⊓ (⨆ a, A a ⊓ (nullValue (L a))ᶜ) ≤
      ⨆ a, A a ⊓ ⨆ q : Condition ℕ,
        nullValue (fun r => bitPattern (nameBits r) q ⊓ B a r) := by
  rw [inf_iSup_eq]
  apply iSup_le
  intro a
  apply le_iSup_of_le a
  apply le_inf (inf_le_right.trans inf_le_left)
  apply le_trans (le_inf inf_le_left
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hdecision a)))
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  apply le_iSup_of_le q
  apply le_trans (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hgood)))
  apply nullValue_of_cover hD Γ _ _ G
  intro r
  have hc : Γ ⊓ (bitPattern (nameBits r) q ⊓ B a r) ≤
      bitPattern (nameBits r) q ⊓ ((L a r)ᶜ ⊔ G r) :=
    le_inf (inf_le_right.trans inf_le_left)
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hbad a r))
  rw [inf_sup_left] at hc
  exact hc.trans (sup_le_sup le_rfl inf_le_right)

variable [Uncountable I]

/-- The comparison square inside a prescribed cylinder is genuinely
nonnull for the product ideal, so the positive-level join covers `Γ`. -/
theorem positive_upper_level_cylinder {K : Sort*}
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ : ProductAlgebra.Algebra X (Set I)) (p : Condition ℕ)
    (A : K → ProductAlgebra.Algebra X (Set I))
    (L : K → bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (Q : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hl : ∀ y, B_ext (fun x => Q x y)) (hr : ∀ x, B_ext (Q x))
    (hsection : ∀ x, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega →
      ∃ a, ∀ y, Γ ⊓ Q x y ≤ A a ⊓ L a y)
    (hcover : ∀ x y, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega →
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ y ⊆ᴮ omega →
      Γ ⊓ (bitPattern (nameBits x) p ⊓ bitPattern (nameBits y) p) ≤ Q x y ⊔ Q y x)
    (hku : ∀ Δ : ProductAlgebra.Algebra X (Set I), Δ ≤ Γ →
      (∀ x, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ x ⊆ᴮ omega → Δ ≤ nullValue (Q x)) →
      Δ ≤ nullValue (ProductRealPairGenerics.pairPredicate Q)) :
    Γ ≤ ⨆ a, A a ⊓ (nullValue (L a))ᶜ := by
  have h := positive_upper_level_value hD Γ (fun r => bitPattern (nameBits r) p)
    A L Q hsection hcover hku
    (inf_le_right.trans (ProductRealInputTransforms.nullValue_pair_transpose Q hl hr).symm.le)
  simpa only [nullValue_pair_rectangle_eq_bot, compl_bot, inf_top_eq] using h

/-- Prescribed-cylinder local bounds use literal ground refinements, not
a subtype quantified over an old Cohen Boolean universe. -/
theorem local_bound_of_positive_levels_subpattern {K : Sort*}
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ : ProductAlgebra.Algebra X (Set I)) (p : Condition ℕ)
    (A : K → ProductAlgebra.Algebra X (Set I))
    (L B : K → bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (G : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hdecision : ∀ a, Γ ⊓ (nullValue (L a))ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (L a r)ᶜ))
    (hinside : ∀ a r, Γ ⊓ L a r ≤ bitPattern (nameBits r) p)
    (hgood : Γ ≤ nullValue G)
    (hbad : ∀ a r, Γ ⊓ B a r ≤ (L a r)ᶜ ⊔ G r) :
    Γ ⊓ (⨆ a, A a ⊓ (nullValue (L a))ᶜ) ≤
      ⨆ a, A a ⊓ ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
        nullValue (fun r => bitPattern (nameBits r) q.val ⊓ B a r) := by
  rw [inf_iSup_eq]
  apply iSup_le
  intro a
  apply le_iSup_of_le a
  apply le_inf (inf_le_right.trans inf_le_left)
  apply le_trans (le_inf inf_le_left
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
      (local_decision_refine Γ p (L a) (hinside a) (hdecision a))))
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  apply le_iSup_of_le q
  apply le_trans (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hgood)))
  apply nullValue_of_cover hD Γ _ _ G
  intro r
  have hc : Γ ⊓ (bitPattern (nameBits r) q.val ⊓ B a r) ≤
      bitPattern (nameBits r) q.val ⊓ ((L a r)ᶜ ⊔ G r) :=
    le_inf (inf_le_right.trans inf_le_left)
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hbad a r))
  rw [inf_sup_left] at hc
  exact hc.trans (sup_le_sup le_rfl inf_le_right)

end Scotts.Cohen.ProductBooleanLocalBounds
end Mod_Scotts_Cohen_ProductBooleanLocalBounds

section Mod_Scotts_Cohen_ProductHereditaryCodeCatalogue
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual hereditary collecting catalogues for product definition codes

The literal hereditary predicate, with the collapse generic as an explicit
parameter, defines the hereditary part of each ambient rank stage. Ambient
Boolean collection followed by a rank bound therefore collects hereditary
code witnesses inside an actual hereditary set. The collecting set may contain
other hereditary elements; decoding will select its code fibers separately.
No hereditary powerset, full ZF, or code-fiber copy theorem is asserted here.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryCodeCatalogue

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure ProductHereditary ProductDefinitionCodes

variable {I : Type}

local instance productHereditaryCodeCatalogueTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable def hereditaryPart (A : bSet (CollapseCohen.Algebra I)) :
    bSet (CollapseCohen.Algebra I) :=
  ProductHereditarySeparation.separate ProductHereditaryFormula.hereditaryFormula
    (.cons (ProductSupportFilterCodes.leftGeneric I) .nil) A

theorem mem_hereditaryPart (A z : bSet (CollapseCohen.Algebra I)) :
    z ∈ᴮ hereditaryPart A = (z ∈ᴮ A) ⊓ hereditary z := by
  rw [hereditaryPart, ProductHereditarySeparation.separate_mem]
  exact congrArg ((z ∈ᴮ A) ⊓ ·)
    (ProductHereditaryFormula.product_hereditaryFormula_realize z)

/-- Only definability of the ambient bound is required. Its elements need
not be hereditary; the literal predicate selects exactly those that are. -/
theorem hereditaryPart_hereditary (A : bSet (CollapseCohen.Algebra I)) :
    ProductMemberDefinitions.definitionValue A ≤ hereditary (hereditaryPart A) := by
  apply hereditary_of_members
  · apply ProductHereditarySeparation.definitionValue_of_uniqueDefinition
      (Scotts.Cohen.separationFormula ProductHereditaryFormula.hereditaryFormula)
      (.cons A (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) (hereditaryPart A) ?_
      (le_top.trans (ProductHereditarySeparation.separate_unique
        ProductHereditaryFormula.hereditaryFormula
        (.cons (ProductSupportFilterCodes.leftGeneric I) .nil) A))
    intro i
    fin_cases i
    · exact le_rfl
    · exact le_top.trans (homName_definitionValue (I := I) Scotts.Forcing.genericFilterName)
  · intro z
    rw [mem_hereditaryPart]
    exact inf_le_right.trans inf_le_right

theorem rank_definitionValue (θ : Ordinal) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductMemberDefinitions.definitionValue (RankHierarchy.stage θ) :=
  (HereditaryRankStages.rank_pureGroundReal θ (ProductSupportDefinitions.supportFilter (∅ : Set I))).trans
    (ProductMemberDefinitions.filter_definition_le (∅ : Set I) Set.countable_empty (RankHierarchy.stage θ))

noncomputable def stage (θ : Ordinal) : bSet (CollapseCohen.Algebra I) :=
  hereditaryPart (RankHierarchy.stage θ)

theorem stage_hereditary (θ : Ordinal) :
    (⊤ : CollapseCohen.Algebra I) ≤ hereditary (stage θ) :=
  (rank_definitionValue (I := I) θ).trans
    (hereditaryPart_hereditary (I := I) (RankHierarchy.stage θ))

theorem mem_stage (θ : Ordinal) (z : bSet (CollapseCohen.Algebra I)) :
    z ∈ᴮ stage θ = (z ∈ᴮ RankHierarchy.stage θ) ⊓ hereditary z :=
  mem_hereditaryPart _ _

theorem stage_transitive (θ : Ordinal) :
    (⊤ : CollapseCohen.Algebra I) ≤ is_transitive (stage θ) := by
  have h : GroundStructure.definitionValue ProductHereditaryFormula.hereditaryFormula
      (.cons (ProductSupportFilterCodes.leftGeneric I) .nil) = hereditary := by
    funext x
    exact ProductHereditaryFormula.product_hereditaryFormula_realize x
  change (⊤ : CollapseCohen.Algebra I) ≤ is_transitive
    (comprehend (GroundStructure.definitionValue ProductHereditaryFormula.hereditaryFormula
      (.cons (ProductSupportFilterCodes.leftGeneric I) .nil)) (RankHierarchy.stage θ))
  rw [h]
  exact HereditaryPredicates.comprehend_stage_transitive (β := CollapseCohen.Algebra I)
    (hereditary (I := I)) (hereditary_ext (I := I)) (hereditary_transitive (I := I)) θ

theorem hereditary_mem_succ_rank (x : bSet (CollapseCohen.Algebra I)) :
    hereditary x ≤ x ∈ᴮ stage (Order.succ (dom x).rank) := by
  rw [mem_stage]
  exact le_inf (le_top.trans (RankHierarchy.name_mem_succ_rank x)) le_rfl

/-- Ambient collection first bounds the witnesses by an arbitrary name.
Its rank then supplies a hereditary collecting set, without choosing a
definition code uniformly or claiming the arbitrary ambient bound is in H. -/
theorem collect_hereditary_values
    (R : bSet (CollapseCohen.Algebra I) → bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I)
    (hleft : ∀ y, B_ext (fun x => R x y)) (hright : ∀ x, B_ext (R x))
    (A : bSet (CollapseCohen.Algebra I)) :
    (⨅ x : bSet (CollapseCohen.Algebra I), imp (x ∈ᴮ A)
      (⨆ y : bSet (CollapseCohen.Algebra I), hereditary y ⊓ R x y)) ≤
      ⨆ B : bSet (CollapseCohen.Algebra I), hereditary B ⊓
        ⨅ x : bSet (CollapseCohen.Algebra I), imp (x ∈ᴮ A)
          (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ B) ⊓ (hereditary y ⊓ R x y)) := by
  let Q : bSet (CollapseCohen.Algebra I) → bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I :=
    fun x y => hereditary y ⊓ R x y
  have hc := bSet_axiom_of_collection Q
    (fun x y z => (B_ext_inf hereditary_ext (hright z)) x y)
    (fun x y z => (B_ext_inf B_ext_const (hleft z)) x y)
  have hb : (⨅ x : bSet (CollapseCohen.Algebra I), imp (x ∈ᴮ A)
      (⨆ y : bSet (CollapseCohen.Algebra I), Q x y)) ≤
      ⨆ B : bSet (CollapseCohen.Algebra I),
        (⨅ x : bSet (CollapseCohen.Algebra I), imp (x ∈ᴮ A)
          (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ B) ⊓ Q x y)) ⊓
        (⨅ y : bSet (CollapseCohen.Algebra I), imp (y ∈ᴮ B)
          (⨆ x : bSet (CollapseCohen.Algebra I), (x ∈ᴮ A) ⊓ Q x y)) :=
    bv_imp_iff.mp (hc.trans (iInf_le _ A)) le_top le_rfl
  apply hb.trans
  apply iSup_le; intro B
  apply le_iSup_of_le (stage (dom B).rank)
  refine le_inf (le_top.trans (stage_hereditary (I := I) _)) ?_
  apply le_iInf; intro x
  rw [← _root_.deduction]
  apply le_trans (b := ⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ B) ⊓ Q x y)
  · exact (le_inf (inf_le_left.trans (inf_le_left.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
  apply iSup_le; intro y
  apply le_iSup_of_le y
  refine le_inf ?_ inf_le_right
  rw [mem_stage]
  exact le_inf
    (mem_of_mem_subset (le_top.trans (RankHierarchy.name_subset_rank B)) inf_le_left)
    (inf_le_right.trans inf_le_left)

theorem collect_codes (A : bSet (CollapseCohen.Algebra I)) :
    HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue A ≤
      ⨆ B : bSet (CollapseCohen.Algebra I), hereditary B ⊓
        ⨅ x : bSet (CollapseCohen.Algebra I), imp (x ∈ᴮ A)
          (⨆ q : bSet (CollapseCohen.Algebra I), (q ∈ᴮ B) ⊓
            (hereditary q ⊓ decodes (ProductSupportFilterCodes.leftGeneric I) q x)) := by
  apply le_trans (b := ⨅ x : bSet (CollapseCohen.Algebra I), imp (x ∈ᴮ A)
    (⨆ q : bSet (CollapseCohen.Algebra I), hereditary q ⊓
      decodes (ProductSupportFilterCodes.leftGeneric I) q x))
  · apply le_iInf; intro x; rw [← _root_.deduction]
    exact (HereditaryPredicates.allValue_member
      (P := ProductMemberDefinitions.definitionValue (I := I)) (T := A) (x := x)
      inf_le_left inf_le_right).trans (exists_hereditary_code (I := I) x)
  · exact collect_hereditary_values
      (fun x q => decodes (ProductSupportFilterCodes.leftGeneric I) q x)
      (decodes_object_ext _) (decodes_code_ext _) A

/-- The collecting catalogue covers every member, although it may also
contain hereditary elements that decode no object of the original set. -/
noncomputable def covers (A B : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  ⨅ x : bSet (CollapseCohen.Algebra I), imp (x ∈ᴮ A)
    (⨆ q : bSet (CollapseCohen.Algebra I), (q ∈ᴮ B) ⊓
      decodes (ProductSupportFilterCodes.leftGeneric I) q x)

theorem covers_ext (A : bSet (CollapseCohen.Algebra I)) : B_ext (covers A) :=
  B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_const)
    (h₂ := B_ext_iSup (h := fun _ => B_ext_inf B_ext_mem_right B_ext_const)))

theorem exists_covering_catalogue (A : bSet (CollapseCohen.Algebra I)) :
    HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue A ≤
      ⨆ B : bSet (CollapseCohen.Algebra I), hereditary B ⊓ covers A B := by
  apply (collect_codes A).trans
  apply iSup_mono; intro B
  apply inf_le_inf_left
  apply le_iInf; intro x
  rw [← _root_.deduction]
  apply le_trans (b := ⨆ q : bSet (CollapseCohen.Algebra I), (q ∈ᴮ B) ⊓
    (hereditary q ⊓ decodes (ProductSupportFilterCodes.leftGeneric I) q x))
  · exact (le_inf (inf_le_left.trans (iInf_le _ x)) inf_le_right).trans bv_imp_elim
  · apply iSup_mono; intro q
    exact inf_le_inf_left _ inf_le_right

/-- A single actual catalogue name retains the full given product condition.
No ambient CH assumption or positivity restriction is needed. -/
theorem exists_catalogue (A : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hm : Γ ≤ HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue A) :
    ∃ B : bSet (CollapseCohen.Algebra I), Γ ≤ hereditary B ∧ Γ ≤ covers A B := by
  obtain ⟨B, hB⟩ := exists_convert (hm.trans (exists_covering_catalogue A))
    (B_ext_inf hereditary_ext (covers_ext A))
  exact ⟨B, hB.trans inf_le_left, hB.trans inf_le_right⟩

end Scotts.Cohen.ProductHereditaryCodeCatalogue
end Mod_Scotts_Cohen_ProductHereditaryCodeCatalogue

section Mod_Scotts_Cohen_ProductHereditaryFunctionRestriction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Restricting an actual product-hereditary functional relation to its
specified domain and range, with all function clauses verified on Γ. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryFunctionRestriction

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing
variable {I : Type}

noncomputable def graph (X Y F : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  BooleanRelations.graph X Y (fun x y => pair x y ∈ᴮ F)

theorem pair_le (X Y F x y : bSet (CollapseCohen.Algebra I)) :
    pair x y ∈ᴮ graph X Y F ≤ pair x y ∈ᴮ F := by
  rw [graph, BooleanRelations.pair_mem_graph _ _ _
    (fun _ => B_ext_pair_mem_left) (fun _ => B_ext_pair_mem_right)]
  exact inf_le_right

theorem graph_hereditary (X Y F : bSet (CollapseCohen.Algebra I))
    (hX : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary X)
    (hY : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary Y)
    (hF : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (graph X Y F) := by
  apply ProductSupportedGraphs.hereditary_graph_of_countable_parameters_top X Y hX hY
    (fun _ : Unit => F) (fun _ => hF.trans (ProductHereditary.hereditary_le_definitionValue _))
    (fun x y => pair x y ∈ᴮ F)
  intro σ h x y
  rw [← Expanded.mapName_pair, ← mapName_mem]
  exact (ArithmeticCheckSets.extensional_top B_ext_mem_right (h ())).symm

theorem is_function (X Y F : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hfun : Γ ≤ bSet.is_func F)
    (htotal : ∀ x, Γ ⊓ (x ∈ᴮ X) ≤ ⨆ y : bSet (CollapseCohen.Algebra I), pair x y ∈ᴮ F)
    (hrange : ∀ x y, Γ ⊓ (pair x y ∈ᴮ F) ≤ y ∈ᴮ Y) :
    Γ ≤ bSet.is_function X Y (graph X Y F) := by
  apply BooleanRelations.graph_is_function X Y (fun x y => pair x y ∈ᴮ F)
    (fun _ => B_ext_pair_mem_left) (fun _ => B_ext_pair_mem_right)
  · intro x
    apply (le_inf inf_le_left (htotal x)).trans
    rw [inf_iSup_eq]
    apply iSup_le; intro y
    exact le_iSup_of_le y (le_inf (hrange x y) inf_le_right)
  · intro x y z
    exact BooleanArithmeticGuardedCovariance.graph_function_output_eq
      (inf_le_left.trans hfun) (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)

end Scotts.Cohen.ProductHereditaryFunctionRestriction
end Mod_Scotts_Cohen_ProductHereditaryFunctionRestriction

section Mod_Scotts_Cohen_ProductUniformizationBelow
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Product uniformization below an arbitrary Boolean condition

The input relation and target set need only be hereditary on the retained
condition. Two-term mixtures give globally hereditary inputs to the proved
product uniformization theorem. The resulting graph is globally hereditary,
single-valued and conull; its containment in the original relation is local.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductUniformizationBelow

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductHereditary ProductCountableDefinability
open ProductHereditarySeparation

variable {I : Type}

local instance productUniformizationBelowTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

private def powersetFormula : bounded_formula GroundStructure.language 2 :=
  .bd_equal (.bd_var 0) (.bd_app (.bd_func .P) (.bd_var 1))

private theorem powersetFormula_realize (y x : bSet (CollapseCohen.Algebra I)) :
    GroundStructure.realize powersetFormula (.cons y (.cons x .nil)) =
      y =ᴮ bv_powerset x := rfl

theorem hereditary_empty :
    (⊤ : CollapseCohen.Algebra I) ≤ hereditary (∅ : bSet (CollapseCohen.Algebra I)) := by
  simpa only [check_empty_eq_empty] using (check_hereditary (I := I) (∅ : PSet)).ge

/-- The actual ambient set of all reals belongs to the product hereditary class. -/
theorem hereditary_reals :
    (⊤ : CollapseCohen.Algebra I) ≤ hereditary (bv_powerset omega) := by
  apply hereditary_of_members
  · exact (check_definitionValue (I := I) PSet.omega).ge.trans
      (definitionValue_operation (I := I) powersetFormula
        (bv_powerset (𝔹 := CollapseCohen.Algebra I)) powersetFormula_realize omega)
  · intro x
    exact (bv_powerset_spec.mpr inf_le_right).trans (real_le_hereditary x)

/-- Mixing hereditary names on complementary conditions produces a globally
hereditary name, even when neither input is globally hereditary. -/
theorem hereditary_mixture (x y : bSet (CollapseCohen.Algebra I))
    (Γ : CollapseCohen.Algebra I) (hx : Γ ≤ hereditary x) (hy : Γᶜ ≤ hereditary y) :
    (⊤ : CollapseCohen.Algebra I) ≤
      hereditary (two_term_mixture Γ Γᶜ inf_compl_eq_bot x y) := by
  obtain ⟨he, hc⟩ := mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot x y
  apply (le_of_eq sup_compl_eq_top.symm).trans
  apply sup_le
  · exact (le_inf (bv_symm he) hx).trans (hereditary_ext x _)
  · exact (le_inf (bv_symm hc) hy).trans (hereditary_ext y _)

/-- Uniformization retains the original condition only in the containment
conclusion. Functionality, heredity and conullness hold globally. -/
theorem exists_conull_uniformization_below [Uncountable I]
    (Y R : bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (hY : Γ ≤ hereditary Y) (hR : Γ ≤ hereditary R)
    (ht : Γ ≤ ⨅ x : bSet (CollapseCohen.Algebra I), imp (x ⊆ᴮ omega)
      (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair x y ∈ᴮ R))) :
    ∃ F : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ hereditary F ∧
      (⊤ : CollapseCohen.Algebra I) ≤ is_func F ∧ Γ ≤ F ⊆ᴮ R ∧
      ProductCategoryIdeal.nullValue (I := I)
        (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
        (fun x => (⨆ y : bSet (CollapseCohen.Algebra I), pair x y ∈ᴮ F)ᶜ) = ⊤ := by
  let Y₀ := two_term_mixture Γ Γᶜ inf_compl_eq_bot Y (∅ : bSet (CollapseCohen.Algebra I))
  have hY₀ : (⊤ : CollapseCohen.Algebra I) ≤ hereditary Y₀ :=
    hereditary_mixture Y ∅ Γ hY (le_top.trans hereditary_empty)
  have heY : Γ ≤ Y₀ =ᴮ Y :=
    (mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot Y (∅ : bSet (CollapseCohen.Algebra I))).1
  let Y' := bSet.insert1 (∅ : bSet (CollapseCohen.Algebra I)) Y₀
  have hY' : (⊤ : CollapseCohen.Algebra I) ≤ hereditary Y' :=
    ProductCountableDefinability.hereditary_insert1 (I := I) ∅ Y₀ hereditary_empty hY₀
  let R₀ : bSet (CollapseCohen.Algebra I) := prod (bv_powerset omega) (bSet.insert1 ∅ ∅)
  have hR₀ : (⊤ : CollapseCohen.Algebra I) ≤ hereditary R₀ :=
    ProductHereditarySeparation.hereditary_prod (I := I) _ _ hereditary_reals
      (ProductCountableDefinability.hereditary_insert1 (I := I) ∅ ∅
        hereditary_empty hereditary_empty)
  let R' := two_term_mixture Γ Γᶜ inf_compl_eq_bot R R₀
  obtain ⟨he, hc⟩ := mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot R R₀
  have hR' : (⊤ : CollapseCohen.Algebra I) ≤ hereditary R' :=
    hereditary_mixture R R₀ Γ hR (le_top.trans hR₀)
  have htotal : (⊤ : CollapseCohen.Algebra I) ≤
      ⨅ x : bSet (CollapseCohen.Algebra I), imp (x ⊆ᴮ omega)
        (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y') ⊓ (pair x y ∈ᴮ R')) := by
    apply le_iInf
    intro x
    rw [← _root_.deduction]
    have hleft : Γ ⊓ (x ⊆ᴮ omega) ≤
        ⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y') ⊓ (pair x y ∈ᴮ R') := by
      have hx : Γ ⊓ (x ⊆ᴮ omega) ≤
          ⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair x y ∈ᴮ R) := by
        rw [_root_.deduction]
        exact ht.trans (iInf_le _ x)
      apply (le_inf inf_le_left hx : Γ ⊓ (x ⊆ᴮ omega) ≤ Γ ⊓
        (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair x y ∈ᴮ R))).trans
      rw [inf_iSup_eq]
      apply iSup_le
      intro y
      apply le_iSup_of_le y
      refine le_inf ?_ ?_
      · change _ ≤ y ∈ᴮ bSet.insert1 ∅ Y₀
        erw [mem_insert1]
        apply le_trans ?_ le_sup_right
        exact (le_inf (inf_le_left.trans (bv_symm heY))
          (inf_le_right.trans inf_le_left)).trans (B_ext_mem_right (x := y) Y Y₀)
      · exact (le_inf (inf_le_left.trans (bv_symm he))
          (inf_le_right.trans inf_le_right)).trans (B_ext_mem_right (x := pair x y) R R')
    have hright : Γᶜ ⊓ (x ⊆ᴮ omega) ≤
        ⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y') ⊓ (pair x y ∈ᴮ R') := by
      apply le_iSup_of_le (∅ : bSet (CollapseCohen.Algebra I))
      refine le_inf ?_ ?_
      · change _ ≤ (∅ : bSet (CollapseCohen.Algebra I)) ∈ᴮ bSet.insert1 ∅ Y₀
        erw [mem_insert1]
        exact bv_refl.trans le_sup_left
      · apply (le_inf (inf_le_left.trans (bv_symm hc)) ?_).trans
          (B_ext_mem_right (x := pair x ∅) R₀ R')
        apply mem_prod (bv_powerset_spec.mp inf_le_right)
        erw [mem_insert1]
        exact bv_refl.trans le_sup_left
    calc
      ⊤ ⊓ (x ⊆ᴮ omega) = (Γ ⊔ Γᶜ) ⊓ (x ⊆ᴮ omega) := by rw [sup_compl_eq_top]
      _ = (Γ ⊓ (x ⊆ᴮ omega)) ⊔ (Γᶜ ⊓ (x ⊆ᴮ omega)) := inf_sup_right _ _ _
      _ ≤ _ := sup_le hleft hright
  obtain ⟨F, hFH, hF, hsub, hnull⟩ :=
    ProductUniformizationConull.exists_conull_uniformization Y' R' ⊤ hY' hR' htotal
  exact ⟨F, hFH, hF, (le_inf he (le_top.trans hsub)).trans
    (B_ext_subset_right (x := F) R' R), top_unique hnull⟩

end Scotts.Cohen.ProductUniformizationBelow
end Mod_Scotts_Cohen_ProductUniformizationBelow

section Mod_Scotts_Cohen_ProductArithmeticGraphFlips
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The finite/infinite flip cover for actual arithmetic queries through a
product-hereditary graph. Conditional covariance is discharged from the
genuine product definition predicates of the query parameters. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductArithmeticGraphFlips

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open OpenReading
open Scotts.Arithmetic.SyntaxTrees

variable {I : Type} [Uncountable I]

local instance productArithmeticGraphFlipsTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Infinite-flip agreement for an actual graph query is covered by
finite-flip agreement on literal ground refinements of the cylinder. -/
theorem graphQuery_finiteFlip_null_cover
    (C : Code (CollapseCohen.Algebra I))
    (F : bSet (CollapseCohen.Algebra I)) (φ : FormulaTree) {n : ℕ}
    (v : Fin n → bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (hC : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue
      (ProductArithmeticGraphRegularity.fields C i))
    (hF : Γ ≤ ProductMemberDefinitions.definitionValue F)
    (hv : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (v i))
    (p : Condition ℕ) :
    Γ ⊓ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => bitPattern (nameBits r) p ⊓
        _root_.biimp (graphQuery C F φ v (infiniteFlipName r))
          (graphQuery C F φ v r)) ≤
      ⨆ m : ℕ, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
        ProductCategoryIdeal.nullValue (I := I)
          (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
          (fun r => bitPattern (nameBits r) q.val ⊓
            _root_.biimp (graphQuery C F φ v (finiteFlipName m r))
              (graphQuery C F φ v r)) :=
  ProductBooleanBitConstancy.finiteFlip_null_cover_of_parameters
    (ProductArithmeticGraphRegularity.parameters C F v) Γ
    (ProductArithmeticGraphRegularity.parameters_definable C F v Γ hC hF hv)
    (graphQuery C F φ v) (graphQuery_ext_real C F φ v)
    (ProductArithmeticGraphRegularity.graphQuery_covariance_below C F φ v) p

end Scotts.Cohen.ProductArithmeticGraphFlips
end Mod_Scotts_Cohen_ProductArithmeticGraphFlips


