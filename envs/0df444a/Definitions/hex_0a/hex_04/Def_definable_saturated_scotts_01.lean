-- Prove2me | Definitions.hex_0a.hex_04.Def_definable_saturated_scotts_01
-- name    : definable_saturated_scotts_01
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:58:20.244481+00:00
-- url     : https://prove2.me/theorems/0a0489cb-48d5-52a0-a460-b3f5c76a2e3e
-- title:
--   Definable saturated arithmetic: forcing and category library (part 01)
-- statement:
--   Part 01 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Category.LocalBounds, Scotts.Cohen.Algebra, Scotts.Cohen.CountableSup, Scotts.Cohen.FreshCoordinates, Scotts.FOL.Composition, Scotts.FOL.ConsistencyTransfer, Scotts.FOL.GenericPresentation, Scotts.FOL.NameEvaluation, ... (16 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.SetNotation
import Mathlib.Order.Zorn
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
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Category_LocalBounds
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The category argument for a uniform nonstandard lower bound

The exceptional-set ideals and the required Kuratowski--Ulam/local-decision
instances are explicit hypotheses. In the intended application they apply
only to relations belonging to the relevant inner model, not to every
arbitrary ambient subset of the product space.
-/

namespace Scotts.Category

universe u v

structure NullIdeal (X : Type u) where
  null : Set X → Prop
  empty_null : null ∅
  mono : ∀ {s t : Set X}, s ⊆ t → null t → null s
  union : ∀ {s t : Set X}, null s → null t → null (s ∪ t)

def transpose {X : Type u} (R : Set (X × X)) : Set (X × X) := Prod.swap ⁻¹' R

def comparison {X : Type u} {M : Type v} [LT M]
    (U : Set X) (h : X → M) (down : M → M) : Set (X × X) :=
  {p | p.1 ∈ U ∧ p.2 ∈ U ∧ down (h p.1) < h p.2}

/-- The two oriented comparisons cover the square, so not every strict
upper level set of the uniformizing function can be negligible. -/
theorem exists_positive_upper_level {X : Type u} {M : Type v} [LinearOrder M]
    (I : NullIdeal X) (J : NullIdeal (X × X)) (U : Set X)
    (A : Set M) (h : X → M) (down : M → M)
    (hpositive : ¬ J.null (U ×ˢ U))
    (hmem : ∀ x ∈ U, h x ∈ A)
    (hdown : ∀ a ∈ A, down a ∈ A ∧ down a < a)
    (hku : (∀ x, I.null {y | (x, y) ∈ comparison U h down}) →
      J.null (comparison U h down))
    (hswap : J.null (comparison U h down) → J.null (transpose (comparison U h down))) :
    ∃ a ∈ A, ¬ I.null {x | x ∈ U ∧ a < h x} := by
  classical
  by_contra hn
  push Not at hn
  have hsections : ∀ x, I.null {y | (x, y) ∈ comparison U h down} := by
    intro x
    by_cases hx : x ∈ U
    · apply I.mono (t := {y | y ∈ U ∧ down (h x) < h y})
      · exact fun y hy => ⟨hy.2.1, hy.2.2⟩
      · exact hn _ (hdown _ (hmem x hx)).1
    · apply I.mono (t := ∅)
      · intro y hy
        exact hx hy.1
      · exact I.empty_null
  have hQ := hku hsections
  apply hpositive
  apply J.mono (t := comparison U h down ∪ transpose (comparison U h down))
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases lt_or_ge (down (h x)) (h y) with hlt | hle
    · exact Or.inl ⟨hx, hy, hlt⟩
    · exact Or.inr ⟨hy, hx,
        (lt_of_lt_of_le (hdown _ (hmem y hy)).2 hle).trans (hdown _ (hmem x hx)).2⟩
  · exact J.union hQ (hswap hQ)

/-- Given local decision for the level sets actually used and a uniformizing
function good off a null set, one bound works on a positive basic subdomain. -/
theorem exists_local_bound {X : Type u} {M : Type v} [LinearOrder M]
    (I : NullIdeal X) (J : NullIdeal (X × X)) (U : Set X)
    (basic : Set (Set X)) (A : Set M) (h : X → M) (down : M → M)
    (P : X → M → Prop)
    (hpositive : ¬ J.null (U ×ˢ U))
    (hmem : ∀ x ∈ U, h x ∈ A)
    (hdown : ∀ a ∈ A, down a ∈ A ∧ down a < a)
    (hku : (∀ x, I.null {y | (x, y) ∈ comparison U h down}) →
      J.null (comparison U h down))
    (hswap : J.null (comparison U h down) → J.null (transpose (comparison U h down)))
    (hdecision : ∀ a ∈ A, ¬ I.null {x | x ∈ U ∧ a < h x} →
      ∃ W ∈ basic, W ⊆ U ∧ I.null {x | x ∈ W ∧ ¬ a < h x})
    (hgood : I.null {x | x ∈ U ∧ ¬ ∀ n < h x, P x n}) :
    ∃ a ∈ A, ∃ W ∈ basic, W ⊆ U ∧ I.null {x | x ∈ W ∧ ¬ ∀ n < a, P x n} := by
  classical
  obtain ⟨a, ha, hlevel⟩ :=
    exists_positive_upper_level I J U A h down hpositive hmem hdown hku hswap
  obtain ⟨W, hW, hWU, hbad⟩ := hdecision a ha hlevel
  refine ⟨a, ha, W, hW, hWU, ?_⟩
  apply I.mono (t := {x | x ∈ W ∧ ¬ a < h x} ∪
    {x | x ∈ U ∧ ¬ ∀ n < h x, P x n})
  · intro x hx
    by_cases hax : a < h x
    · right
      refine ⟨hWU hx.1, ?_⟩
      intro hall
      exact hx.2 (fun n hn => hall n (hn.trans hax))
    · exact Or.inl ⟨hx.1, hax⟩
  · exact I.union hbad hgood

end Scotts.Category
end Mod_Scotts_Category_LocalBounds

section Mod_Scotts_Cohen_Algebra
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Finite conditions in the ordinary Cohen algebra

The index type is arbitrary. For adding `I` many reals, instantiate it with
`I × ℕ`. Finite conditions specify disjoint finite sets of positive and negative
coordinates. Their clopen cylinders are dense in the regular-open completion.
No assertion about Boolean-valued models, cardinal preservation, or OD is made here.
-/

open Set CantorSpace Flypitch Flypitch.Regular Flypitch.RegularOpens

namespace Scotts.Cohen

universe u

abbrev Algebra (I : Type u) := RegularOpens (Set I)

theorem ccc (I : Type u) : CCC (Algebra I) :=
  CCC_regular_opens countable_chain_condition_set

/-- A finite consistent partial assignment of truth values to coordinates. -/
structure Condition (I : Type u) where
  positive : Finset I
  negative : Finset I
  disjoint : Disjoint positive negative

namespace Condition

variable {I : Type u}

def cylinder (p : Condition I) : Set (Set I) :=
  principalOpenFinset p.positive ∩ coPrincipalOpenFinset p.negative

theorem mem_cylinder (p : Condition I) (x : Set I) :
    x ∈ p.cylinder ↔ (↑p.positive : Set I) ⊆ x ∧ (↑p.negative : Set I) ⊆ xᶜ :=
  Iff.rfl

theorem cylinder_clopen (p : Condition I) : IsClopen p.cylinder := by
  classical
  exact (isClopen_principalOpenFinset _).inter (isClopen_coPrincipalOpenFinset _)

theorem cylinder_nonempty (p : Condition I) : p.cylinder.Nonempty := by
  classical
  refine ⟨↑p.positive, Set.Subset.rfl, ?_⟩
  intro i hi hpos
  exact Finset.disjoint_left.mp p.disjoint hpos hi

def value (p : Condition I) : Algebra I :=
  ⟨p.cylinder, isRegularOpen_of_isClopen p.cylinder_clopen⟩

theorem value_pos (p : Condition I) : ⊥ < p.value :=
  bot_lt_iff.mpr p.cylinder_nonempty

/-- Membership in the cylinder depends only on the coordinates explicitly assigned. -/
theorem cylinder_agreement (p : Condition I) {x y : Set I}
    (h : ∀ i, i ∈ p.positive ∨ i ∈ p.negative → (i ∈ x ↔ i ∈ y)) :
    x ∈ p.cylinder ↔ y ∈ p.cylinder := by
  constructor
  · rintro ⟨hp, hn⟩
    exact ⟨fun i hi => (h i (Or.inl hi)).mp (hp hi),
      fun i hi hiy => hn hi ((h i (Or.inr hi)).mpr hiy)⟩
  · rintro ⟨hp, hn⟩
    exact ⟨fun i hi => (h i (Or.inl hi)).mpr (hp hi),
      fun i hi hix => hn hi ((h i (Or.inr hi)).mp hix)⟩

end Condition

/-- Every point of an open set has a finite-condition neighbourhood inside it. -/
theorem exists_condition_neighbourhood {I : Type u} {U : Set (Set I)}
    (hU : IsOpen U) {x : Set I} (hx : x ∈ U) :
    ∃ p : Condition I, x ∈ p.cylinder ∧ p.cylinder ⊆ U := by
  classical
  obtain ⟨B, hB, hxB, hBU⟩ :=
    is_topological_basis_standardBasis.exists_subset_of_mem_open hx hU
  rcases hB with ⟨pos, neg, rfl, hd⟩ | hB
  · refine ⟨⟨pos, neg, hd⟩, ?_, ?_⟩ <;>
      simpa only [Condition.cylinder, principalOpenFinset_eq_inter,
        coPrincipalOpenFinset_eq_inter] using (by assumption)
  · have : B = ∅ := hB
    exact (this ▸ hxB).elim

/-- The nonzero finite-condition values are order dense in the Cohen algebra. -/
theorem exists_condition_below {I : Type u} {b : Algebra I} (hb : ⊥ < b) :
    ∃ p : Condition I, p.value ≤ b := by
  obtain ⟨x, hx⟩ := bot_lt_iff.mp hb
  obtain ⟨p, _, hp⟩ := exists_condition_neighbourhood
    (isOpen_of_isRegularOpen b.property) hx
  exact ⟨p, hp⟩

/-- Every Boolean value is the supremum of all finite conditions below it. -/
theorem eq_iSup_conditions {I : Type u} (b : Algebra I) :
    b = ⨆ p : {p : Condition I // p.value ≤ b}, p.val.value := by
  apply le_antisymm
  · intro x hx
    obtain ⟨p, hxp, hpb⟩ := exists_condition_neighbourhood
      (isOpen_of_isRegularOpen b.property) hx
    exact (le_iSup (fun p : {p : Condition I // p.value ≤ b} => p.val.value)
      ⟨p, hpb⟩) hxp
  · exact iSup_le fun p => p.property

end Scotts.Cohen
end Mod_Scotts_Cohen_Algebra

section Mod_Scotts_Cohen_CountableSup
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Countable subfamilies in a ccc complete Boolean algebra

A maximal disjoint family of nonzero elements refining a given family has the same supremum.
The countable chain condition makes the refinement countable; choosing one original element
above each member gives a countable subfamily with the original supremum.

The index type may live in a different universe from the Boolean algebra. The application of
Flypitch's `CCC` is to a subtype of the Boolean algebra, so it respects that definition's
same-universe restriction.
-/

universe u v

namespace Scotts.Cohen

variable {β : Type u} [CompleteBooleanAlgebra β]

/-- Every family in a ccc complete Boolean algebra has a countable subfamily with the
same supremum. No nonemptiness assumption is needed. -/
theorem exists_countable_iSup_eq (hccc : CCC β) {ι : Type v} (f : ι → β) :
    ∃ s : Set ι, s.Countable ∧ (⨆ i ∈ s, f i) = ⨆ i, f i := by
  classical
  let Good : Set β → Prop := fun A =>
    (∀ a ∈ A, (⊥ : β) < a ∧ ∃ i, a ≤ f i) ∧
      A.Pairwise (fun a b => a ⊓ b ≤ ⊥)
  obtain ⟨A, hA, hmax⟩ : ∃ A, Maximal Good A := by
    apply zorn_subset {A | Good A}
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun B hB => Set.subset_sUnion_of_mem hB⟩
    · intro a ha
      obtain ⟨B, hB, haB⟩ := Set.mem_sUnion.mp ha
      exact (hc hB).1 a haB
    · intro a ha b hb hab
      obtain ⟨B, hB, haB⟩ := Set.mem_sUnion.mp ha
      obtain ⟨C, hC, hbC⟩ := Set.mem_sUnion.mp hb
      obtain rfl | hBC := eq_or_ne B C
      · exact (hc hB).2 haB hbC hab
      · rcases hchain hB hC hBC with hBC | hCB
        · exact (hc hC).2 (hBC haB) hbC hab
        · exact (hc hB).2 haB (hCB hbC) hab
  have hcount : A.Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply hccc A Subtype.val
    · intro a
      exact (hA.1 a a.property).1
    · intro a b hab
      exact hA.2 a.property b.property (fun heq => hab (Subtype.ext heq))
  have hcover : ∀ i, f i ≤ sSup A := by
    intro i
    by_contra hi
    let r := f i ⊓ (sSup A)ᶜ
    have hrne : r ≠ ⊥ := by
      intro hr
      apply hi
      calc
        f i = f i ⊓ sSup A ⊔ r := (sup_inf_inf_compl (x := f i) (y := sSup A)).symm
        _ = f i ⊓ sSup A := by rw [hr, sup_bot_eq]
        _ ≤ sSup A := inf_le_right
    have hrpos : (⊥ : β) < r := bot_lt_iff_ne_bot.mpr hrne
    have hdisj : ∀ a ∈ A, r ⊓ a ≤ ⊥ := by
      intro a ha
      calc
        r ⊓ a ≤ (sSup A)ᶜ ⊓ sSup A := inf_le_inf inf_le_right (le_sSup ha)
        _ = ⊥ := compl_inf_eq_bot
    have hinsert : Good (insert r A) := by
      constructor
      · intro a ha
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · exact ⟨hrpos, i, inf_le_left⟩
        · exact hA.1 a ha
      · intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · rcases Set.mem_insert_iff.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact hdisj b hb
        · rcases Set.mem_insert_iff.mp hb with rfl | hb
          · simpa only [inf_comm] using hdisj a ha
          · exact hA.2 ha hb hab
    have hrmem : r ∈ A := hmax hinsert (Set.subset_insert r A) (Set.mem_insert r A)
    exact hrne (le_antisymm (by simpa only [inf_idem] using hdisj r hrmem) bot_le)
  let g : A → ι := fun a => (hA.1 a a.property).2.choose
  have hg : ∀ a : A, (a : β) ≤ f (g a) :=
    fun a => (hA.1 a a.property).2.choose_spec
  have : Countable A := hcount.to_subtype
  refine ⟨Set.range g, Set.countable_range g, le_antisymm ?_ ?_⟩
  · exact iSup_le fun i => iSup_le fun _ => le_iSup f i
  · apply iSup_le
    intro i
    apply (hcover i).trans
    apply sSup_le
    intro a ha
    exact (hg ⟨a, ha⟩).trans
      (le_iSup_of_le (g ⟨a, ha⟩)
        (le_iSup_of_le (show g ⟨a, ha⟩ ∈ Set.range g from ⟨⟨a, ha⟩, rfl⟩) le_rfl))

/-- Set-indexed form: a countable subset suffices to compute any supremum. -/
theorem exists_countable_sSup_eq (hccc : CCC β) (s : Set β) :
    ∃ t ⊆ s, t.Countable ∧ sSup t = sSup s := by
  obtain ⟨a, hac, ha⟩ := exists_countable_iSup_eq hccc (fun x : s => (x : β))
  refine ⟨Subtype.val '' a, ?_, hac.image _, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rw [sSup_image]
    rw [ha]
    exact (sSup_eq_iSup' s).symm

end Scotts.Cohen
end Mod_Scotts_Cohen_CountableSup

section Mod_Scotts_Cohen_FreshCoordinates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Placing countably many coordinates outside a prescribed countable factor

A bijection between the complements of two countable coordinate sets can send a prescribed
countable set of source coordinates outside a larger prescribed countable target set. This
is the fresh-coordinate choice needed for relative factor placement.
-/

namespace Scotts.Cohen

universe u
variable {I : Type u} [Uncountable I]

theorem exists_complement_equiv_avoiding (s₀ s t r : Set I)
    (hs₀ : s₀.Countable) (ht : t.Countable) (hr : r.Countable) (hst : s ⊆ t) :
    ∃ e : {i : I // i ∉ s₀} ≃ {i : I // i ∉ s},
      ∀ i : {i : I // i ∉ s₀}, i.val ∈ r → (e i).val ∉ t := by
  classical
  let A := {i : I // i ∉ s₀}
  let B := {i : I // i ∉ s}
  let D : Set A := Subtype.val ⁻¹' r
  have hD : D.Countable := hr.preimage Subtype.val_injective
  have hsmall (q : Set I) (hq : q.Countable) : Cardinal.mk q < Cardinal.mk I :=
    (Cardinal.le_aleph0_iff_set_countable.mpr hq).trans_lt Cardinal.aleph0_lt_mk
  have hA : Cardinal.mk A = Cardinal.mk I := Cardinal.mk_compl_of_infinite s₀ (hsmall s₀ hs₀)
  have hB : Cardinal.mk B = Cardinal.mk I := Cardinal.mk_compl_of_infinite s (hsmall s (ht.mono hst))
  have hT : Cardinal.mk {i : I // i ∉ t} = Cardinal.mk I :=
    Cardinal.mk_compl_of_infinite t (hsmall t ht)
  have hDle : Cardinal.mk D ≤ Cardinal.mk {i : I // i ∉ t} := by
    rw [hT]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr hD).trans Cardinal.aleph0_lt_mk.le
  obtain ⟨f⟩ := (Cardinal.le_def D {i : I // i ∉ t}).mp hDle
  let f' : D ↪ B := {
    toFun := fun i => ⟨(f i).val, fun his => (f i).property (hst his)⟩
    inj' := by
      intro i j h
      exact f.injective (Subtype.ext (congrArg (fun z : B => z.val) h)) }
  have hDlt : Cardinal.mk D < Cardinal.mk A := by
    rw [hA]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr hD).trans_lt Cardinal.aleph0_lt_mk
  obtain ⟨e, he⟩ := Cardinal.extend_function_of_lt f' hDlt
    (Cardinal.eq.mp (hA.trans hB.symm))
  refine ⟨e, ?_⟩
  intro i hir
  have hval := congrArg Subtype.val (he ⟨i, hir⟩)
  change (e i).val = (f ⟨i, hir⟩).val at hval
  rw [hval]
  exact (f ⟨i, hir⟩).property

end Scotts.Cohen
end Mod_Scotts_Cohen_FreshCoordinates

section Mod_Scotts_FOL_Composition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Semantics-preserving insertion of already verified predicates into larger formulas. -/

open FirstOrder FirstOrder.Language

namespace Scotts.FOL.Composition

universe u v w
variable {K : Language.{u, v}} {M : Type w} [K.Structure M] {k n : ℕ}

private theorem assignment_eq (xs : Fin n → M) :
    xs ∘ Sum.elim Empty.elim id = Sum.elim default xs := by
  funext i
  cases i with
  | inl e => exact e.elim
  | inr j => rfl

theorem freeFormula_realize (φ : K.BoundedFormula Empty k) (xs : Fin k → M) :
    (freeFormula φ).Realize xs ↔ φ.Realize default xs := by
  simp only [freeFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  rw [assignment_eq]
  rfl

theorem insertFormula_realize (φ : K.BoundedFormula Empty k)
    (ts : Fin k → K.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (insertFormula φ ts).Realize default xs ↔
      φ.Realize default (fun i => (ts i).realize (Sum.elim default xs)) := by
  rw [insertFormula, Formula.realize_relabel_sumInr]
  rw [Formula.Realize, BoundedFormula.realize_subst]
  change Formula.Realize (freeFormula φ) _ ↔ _
  rw [freeFormula_realize]
  simp only [Term.realize_relabel, assignment_eq]

open Erdos501.FOL in
theorem predicateF_realize {M : Type w} [L.Structure M] {k n : ℕ}
    (φ : L.BoundedFormula Empty k) (ts : Fin k → Tm) (xs : Fin n → M) :
    (predicateF φ ts n).Realize default xs ↔
      φ.Realize default (fun i => (ts i n).realize (Sum.elim default xs)) :=
  insertFormula_realize φ _ xs

open Erdos501.FOL in
theorem predicateF_realize_env {M : Type w} [L.Structure M] {k n : ℕ}
    (φ : L.BoundedFormula Empty k) (ts : Fin k → Tm)
    (e : Empty → M) (xs : Fin n → M) :
    (predicateF φ ts n).Realize e xs ↔
      φ.Realize e (fun i => (ts i n).realize (Sum.elim e xs)) := by
  rw [show e = (default : Empty → M) from Subsingleton.elim _ _]
  exact predicateF_realize φ ts xs

open Erdos501.FOL in
@[simp] theorem predicateF_one_realize {M : Type w} [L.Structure M] {n : ℕ} {e : Empty → M}
    (φ : L.BoundedFormula Empty 1) (t : Tm) (xs : Fin n → M) :
    (predicateF φ ![t] n).Realize e xs ↔
      φ.Realize default ![(t n).realize (Sum.elim default xs)] := by
  rw [show e = default from Subsingleton.elim _ _, predicateF_realize]
  apply Iff.of_eq
  apply congrArg (φ.Realize default)
  funext i
  fin_cases i
  rfl

open Erdos501.FOL in
@[simp] theorem predicateF_two_realize {M : Type w} [L.Structure M] {n : ℕ} {e : Empty → M}
    (φ : L.BoundedFormula Empty 2) (t₀ t₁ : Tm) (xs : Fin n → M) :
    (predicateF φ ![t₀, t₁] n).Realize e xs ↔
      φ.Realize default ![(t₀ n).realize (Sum.elim default xs),
        (t₁ n).realize (Sum.elim default xs)] := by
  rw [show e = default from Subsingleton.elim _ _, predicateF_realize]
  apply Iff.of_eq
  apply congrArg (φ.Realize default)
  funext i
  fin_cases i <;> rfl

open Erdos501.FOL in
@[simp] theorem predicateF_four_realize {M : Type w} [L.Structure M] {n : ℕ} {e : Empty → M}
    (φ : L.BoundedFormula Empty 4) (t₀ t₁ t₂ t₃ : Tm) (xs : Fin n → M) :
    (predicateF φ ![t₀, t₁, t₂, t₃] n).Realize e xs ↔
      φ.Realize default ![(t₀ n).realize (Sum.elim default xs),
        (t₁ n).realize (Sum.elim default xs), (t₂ n).realize (Sum.elim default xs),
        (t₃ n).realize (Sum.elim default xs)] := by
  rw [show e = default from Subsingleton.elim _ _, predicateF_realize]
  apply Iff.of_eq
  apply congrArg (φ.Realize default)
  funext i
  fin_cases i <;> rfl

end Scotts.FOL.Composition
end Mod_Scotts_FOL_Composition

section Mod_Scotts_FOL_ConsistencyTransfer
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# From forcing a translated sentence to Mathlib satisfiability

The parameter `φ` is an actual sentence in the existing Mathlib set-theory language;
`tr φ` is its syntax-preserving translation to Flypitch. No substitute proposition or
uninterpreted predicate is introduced here. Boolean soundness and ordinary completeness,
together with the existing semantic translation, yield a nonempty Mathlib model of
`ZFC ∪ {φ}` whenever a nonzero Boolean condition forces `tr φ` in a Boolean model of ZFC.

These are general transfer results. They do not assert that any particular Scott sentence
is forced. The forcing proof and the semantic faithfulness of that sentence remain separate
obligations. The imports avoid the Erdős-specific independence and forcing branches.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open Fol Erdos501.FOL

namespace Scotts.FOL

/-- Completeness provides a nonempty countermodel to any unprovable Flypitch sentence. -/
theorem exists_flypitch_countermodel {T : SentTheory L_ZFC} {ψ : sentence L_ZFC}
    (h : ¬ (T ⊢ₛ' ψ)) :
    ∃ S : Fol.Structure L_ZFC, Nonempty S.carrier ∧ (S ⊨ₜ T) ∧ ¬ (S ⊨ₘ ψ) := by
  rw [Fol.completeness] at h
  by_contra hcon
  apply h
  intro S hne hT
  by_contra hψ
  exact hcon ⟨S, hne, hT, hψ⟩

section TwoValued

attribute [local instance] toM

/-- A model of Flypitch ZFC satisfying the translation of `φ` gives satisfiability of the
Mathlib theory with `φ` adjoined. Mathlib's downward Löwenheim–Skolem theorem handles the
different universes of the two presentations. -/
theorem isSatisfiable_of_flypitch_model (S : Fol.Structure L_ZFC) [Nonempty S.carrier]
    (hZ : S ⊨ₜ _root_.ZFC) {φ : L.Sentence} (hφ : S ⊨ₘ tr φ) :
    (Erdos501.FOL.ZFC ∪ {φ}).IsSatisfiable := by
  have : S.carrier ⊨ Erdos501.FOL.ZFC ∪ {φ} :=
    Theory.model_union_iff.mpr
      ⟨toM_models_ZFC S hZ,
        Theory.model_singleton_iff.mpr ((realize_sentence_tr S φ).mpr hφ)⟩
  exact Theory.Model.isSatisfiable S.carrier

/-- Mathlib semantic entailment transfers to Flypitch provability of the actual translation. -/
theorem sprovable_of_models {φ : L.Sentence} (h : Erdos501.FOL.ZFC ⊨ᵇ φ) :
    _root_.ZFC ⊢ₛ' tr φ := by
  rw [Fol.completeness]
  intro S hne hZ
  have := hne
  have : S.carrier ⊨ Erdos501.FOL.ZFC := toM_models_ZFC S hZ
  exact (realize_sentence_tr S φ).mp (h.realize_sentence S.carrier)

end TwoValued

/-- Flypitch nonprovability implies failure of Mathlib semantic entailment. -/
theorem not_models_of_not_sprovable {φ : L.Sentence}
    (h : ¬ (_root_.ZFC ⊢ₛ' tr φ)) : ¬ (Erdos501.FOL.ZFC ⊨ᵇ φ) :=
  fun hm => h (sprovable_of_models hm)

/-- If Flypitch does not refute the translation of `φ`, then Mathlib ZFC with `φ` adjoined
has a nonempty model. -/
theorem isSatisfiable_of_not_sprovable_neg {φ : L.Sentence}
    (h : ¬ (_root_.ZFC ⊢ₛ' bd_not (tr φ))) :
    (Erdos501.FOL.ZFC ∪ {φ}).IsSatisfiable := by
  obtain ⟨S, hne, hZ, hφ⟩ := exists_flypitch_countermodel h
  have := hne
  apply isSatisfiable_of_flypitch_model S hZ
  exact not_not.mp ((not_congr Fol.realize_sentence_not).mp hφ)

/-- The corresponding nonrefutability statement in Mathlib's semantic notation. -/
theorem not_models_not_of_not_sprovable_neg {φ : L.Sentence}
    (h : ¬ (_root_.ZFC ⊢ₛ' bd_not (tr φ))) :
    ¬ (Erdos501.FOL.ZFC ⊨ᵇ φ.not) :=
  not_models_of_not_sprovable (φ := φ.not) h

section BooleanValued

variable {β : Type*} [CompleteBooleanAlgebra β]

/-- A nonzero condition forcing `tr φ` in a Boolean model of ZFC prevents a proof of
its negation. This formulation does not require that the condition be the top element. -/
theorem not_sprovable_neg_of_boolean_model (S : bStructure L_ZFC β) [Nonempty S]
    (hZ : ⊤ ⊩ₜ[S] _root_.ZFC) {Γ : β} (hΓ : (⊥ : β) < Γ)
    {φ : L.Sentence} (hφ : Γ ⊩[S] tr φ) :
    ¬ (_root_.ZFC ⊢ₛ' bd_not (tr φ)) := by
  apply unprovable_of_model_neg S hZ hΓ
  exact Fol.forced_in_not.mpr hφ

/-- Boolean truth of the actual translated sentence produces a nonempty Mathlib model
of ZFC together with that sentence. -/
theorem isSatisfiable_of_boolean_model (S : bStructure L_ZFC β) [Nonempty S]
    (hZ : ⊤ ⊩ₜ[S] _root_.ZFC) {Γ : β} (hΓ : (⊥ : β) < Γ)
    {φ : L.Sentence} (hφ : Γ ⊩[S] tr φ) :
    (Erdos501.FOL.ZFC ∪ {φ}).IsSatisfiable :=
  isSatisfiable_of_not_sprovable_neg
    (not_sprovable_neg_of_boolean_model S hZ hΓ hφ)

/-- The same Boolean-model hypothesis gives Mathlib nonrefutability. -/
theorem not_models_not_of_boolean_model (S : bStructure L_ZFC β) [Nonempty S]
    (hZ : ⊤ ⊩ₜ[S] _root_.ZFC) {Γ : β} (hΓ : (⊥ : β) < Γ)
    {φ : L.Sentence} (hφ : Γ ⊩[S] tr φ) :
    ¬ (Erdos501.FOL.ZFC ⊨ᵇ φ.not) :=
  not_models_not_of_not_sprovable_neg
    (not_sprovable_neg_of_boolean_model S hZ hΓ hφ)

end BooleanValued

section Forcing

variable {β : Type 0} [NontrivialCompleteBooleanAlgebra β]

/-- For the Boolean-valued universe, its ZFC axioms are supplied by Flypitch's fundamental
theorem of forcing. Thus only forcing the translated sentence remains as a hypothesis. -/
theorem isSatisfiable_of_forces {φ : L.Sentence} (hφ : ⊤ ⊩[V β] tr φ) :
    (Erdos501.FOL.ZFC ∪ {φ}).IsSatisfiable := by
  have : Nonempty (V β) := ⟨bSet.empty⟩
  exact isSatisfiable_of_boolean_model (V β) bSet_models_ZFC nontrivial_bot_lt_top hφ

/-- Forcing a translated sentence also proves that Mathlib ZFC does not refute it. -/
theorem not_models_not_of_forces {φ : L.Sentence} (hφ : ⊤ ⊩[V β] tr φ) :
    ¬ (Erdos501.FOL.ZFC ⊨ᵇ φ.not) := by
  have : Nonempty (V β) := ⟨bSet.empty⟩
  exact not_models_not_of_boolean_model (V β) bSet_models_ZFC nontrivial_bot_lt_top hφ

end Forcing

end Scotts.FOL
end Mod_Scotts_FOL_ConsistencyTransfer

section Mod_Scotts_FOL_GenericPresentation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Genericity relative to fixed ground tables: the Boolean carrier, meet and
complement graphs, and the set of all ground predense-family codes. -/

namespace Scotts.FOL.GenericPresentation

open FirstOrder FirstOrder.Language Erdos501.FOL

def genericPresentationF (H B M C D : Tm) : Fm := andF (subsetF H B)
  (andF
    (allF fun a => allF fun b => allF fun c =>
      impF (app2F M (varT a) (varT b) (varT c))
        (iffF (memF (varT c) H) (andF (memF (varT a) H) (memF (varT b) H))))
    (andF
      (allF fun a => allF fun b => impF (appF C (varT a) (varT b))
        (iffF (memF (varT b) H) (notF (memF (varT a) H))))
      (allIn D fun d => exIn (varT d) fun b => memF (varT b) H)))

def genericPresentationFormula : L.BoundedFormula Empty 5 :=
  genericPresentationF (varT 0) (varT 1) (varT 2) (varT 3) (varT 4) 5

end Scotts.FOL.GenericPresentation
end Mod_Scotts_FOL_GenericPresentation

section Mod_Scotts_FOL_NameEvaluation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A literal first-order graph certificate for evaluating set-coded forcing names.
Its existence and uniqueness in the Boolean universe are separate proof obligations. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.FOL.NameEvaluation

universe u

def evaluationGraphF (H D f : Tm) : Fm := andF
  (allIn D fun d => exF fun V => andF (appF f (varT d) (varT V))
    (allF fun W => impF (appF f (varT d) (varT W)) (eqF (varT W) (varT V))))
  (andF
    (allIn f fun z => exIn D fun d => exF fun V =>
      eqF (varT z) (pairT (varT d) (varT V)))
    (andF
      (allIn D fun d => allF fun a => allF fun b =>
        impF (memF (pairT (varT a) (varT b)) (varT d)) (memF (varT a) D))
      (allF fun d => allF fun V => impF (appF f (varT d) (varT V))
        (allF fun z => iffF (memF (varT z) (varT V))
          (exIn D fun a => exIn H fun b => andF
            (memF (pairT (varT a) (varT b)) (varT d))
            (appF f (varT a) (varT z)))))))

def evaluatesF (H c x : Tm) : Fm := exF fun D => exF fun f => andF
  (evaluationGraphF H (varT D) (varT f))
  (andF (memF c (varT D)) (appF (varT f) c x))

def evaluationGraphFormula : L.BoundedFormula Empty 3 :=
  evaluationGraphF (varT 0) (varT 1) (varT 2) 3

def evaluatesFormula : L.BoundedFormula Empty 3 := evaluatesF (varT 0) (varT 1) (varT 2) 3

/-- Ordinary set semantics of the displayed recursion certificate. -/
def IsEvaluationGraph (H D f : ZFSet.{u}) : Prop :=
  (∀ d ∈ D, ∃ V, ZFSet.pair d V ∈ f ∧ ∀ W, ZFSet.pair d W ∈ f → W = V) ∧
  (∀ z ∈ f, ∃ d ∈ D, ∃ V, z = ZFSet.pair d V) ∧
  (∀ d ∈ D, ∀ a b, ZFSet.pair a b ∈ d → a ∈ D) ∧
  (∀ d V, ZFSet.pair d V ∈ f → ∀ z,
    z ∈ V ↔ ∃ a ∈ D, ∃ b ∈ H, ZFSet.pair a b ∈ d ∧ ZFSet.pair a z ∈ f)

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl

@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem evaluationGraphFormula_realize_iff (H D f : ZFSet.{0}) :
    evaluationGraphFormula.Realize default ![H, D, f] ↔ IsEvaluationGraph H D f := by
  simp [evaluationGraphFormula, evaluationGraphF, appF, allIn, exIn,
    allF, exF, andF, impF, iffF, memF, eqF,
    BoundedFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_iff,
    Relations.boundedFormula₂, Relations.boundedFormula,
    Term.bdEqual, Term.realize, varT, pairT, IsEvaluationGraph]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem evaluatesFormula_realize_iff (H c x : ZFSet.{0}) :
    evaluatesFormula.Realize default ![H, c, x] ↔
      ∃ D f, IsEvaluationGraph H D f ∧ c ∈ D ∧ ZFSet.pair c x ∈ f := by
  simp [evaluatesFormula, evaluatesF, evaluationGraphF, appF, allIn, exIn,
    allF, exF, andF, impF, iffF, memF, eqF,
    BoundedFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_iff,
    Relations.boundedFormula₂, Relations.boundedFormula,
    Term.bdEqual, Term.realize, varT, pairT, IsEvaluationGraph, and_assoc]

end Scotts.FOL.NameEvaluation
end Mod_Scotts_FOL_NameEvaluation

section Mod_Scotts_Forcing_Automorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Boolean automorphisms acting on actual forcing names

An order automorphism of a complete Boolean algebra preserves all Boolean operations and
arbitrary suprema and infima. Applying it recursively to the coefficients of a `bSet` defines
an action on actual names. Equality and membership covariance are proved from their recursive
definitions; they are not assumptions on the action. Ground-model check names are fixed.
-/

open bSet
open scoped Flypitch

namespace Scotts.Forcing

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

/-- Apply a Boolean automorphism to every coefficient of an actual forcing name. -/
noncomputable def mapName (σ : β ≃o β) : bSet β → bSet β
  | .mk α A B => .mk α (fun i => mapName σ (A i)) (fun i => σ (B i))

@[simp] theorem mapName_mk (σ : β ≃o β) {α : Type u} (A : α → bSet β) (B : α → β) :
    mapName σ (.mk α A B) = .mk α (fun i => mapName σ (A i)) (fun i => σ (B i)) := rfl

@[simp] theorem mapName_refl (x : bSet β) : mapName (OrderIso.refl β) x = x := by
  induction x with
  | mk α A B ih => simp only [mapName_mk, ih, OrderIso.refl_apply]

@[simp] theorem mapName_comp (σ τ : β ≃o β) (x : bSet β) :
    mapName τ (mapName σ x) = mapName (σ.trans τ) x := by
  induction x with
  | mk α A B ih => simp only [mapName_mk, ih, OrderIso.trans_apply]

@[simp] theorem mapName_symm_mapName (σ : β ≃o β) (x : bSet β) :
    mapName σ.symm (mapName σ x) = x := by
  induction x with
  | mk α A B ih => simp only [mapName_mk, ih, OrderIso.symm_apply_apply]

/-- The recursive action is a genuine bijection on names, with the inverse automorphism
providing its inverse. -/
noncomputable def nameEquiv (σ : β ≃o β) : bSet β ≃ bSet β where
  toFun := mapName σ
  invFun := mapName σ.symm
  left_inv := mapName_symm_mapName σ
  right_inv x := by simpa only [OrderIso.symm_symm] using mapName_symm_mapName σ.symm x

theorem map_imp (σ : β ≃o β) (a b : β) : σ (imp a b) = imp (σ a) (σ b) := by
  simp only [imp, map_sup, map_compl']

/-- Covariance of Boolean equality under the recursively defined action. -/
theorem mapName_bv_eq (σ : β ≃o β) (x y : bSet β) :
    mapName σ x =ᴮ mapName σ y = σ (x =ᴮ y) := by
  induction x generalizing y with
  | mk α A B ih =>
    cases y with
    | mk α' A' B' =>
      simp only [mapName_mk, bv_eq, OrderIso.map_inf, OrderIso.map_iInf,
        OrderIso.map_iSup, map_imp, ih]

/-- Covariance of Boolean membership under the same action. -/
theorem mapName_mem (σ : β ≃o β) (x y : bSet β) :
    mapName σ x ∈ᴮ mapName σ y = σ (x ∈ᴮ y) := by
  cases y with
  | mk α A B =>
    simp only [mapName_mk, bSet.mem, mapName_bv_eq, OrderIso.map_iSup, OrderIso.map_inf]

/-- Covariance also holds for Boolean-valued subsethood. -/
theorem mapName_subset (σ : β ≃o β) (x y : bSet β) :
    mapName σ x ⊆ᴮ mapName σ y = σ (x ⊆ᴮ y) := by
  cases x with
  | mk α A B =>
    simp only [mapName_mk, bSet.subset, mapName_mem, OrderIso.map_iInf, map_imp]

/-- All ground-model check names are fixed as names, before taking Boolean equality. -/
@[simp] theorem mapName_check (σ : β ≃o β) (x : PSet.{u}) :
    mapName σ (check x) = check x := by
  induction x with
  | mk α A ih => simp only [check, mapName_mk, ih, map_top]

@[simp] theorem mapName_of_nat (σ : β ≃o β) (n : ℕ) :
    mapName σ (of_nat n) = of_nat n := mapName_check σ _

@[simp] theorem mapName_omega (σ : β ≃o β) :
    mapName σ omega = omega := mapName_check σ _

end Scotts.Forcing
end Mod_Scotts_Forcing_Automorphisms

section Mod_Scotts_Forcing_BooleanFinalSegments
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A cover by proper final segments gives an actual Boolean coinitial
family. The maximum principle chooses one name outside each final segment.
For a countable index type this is a countable family of names, suitable for
the literal saturation-extraction theorem. -/

namespace Scotts.Forcing

open bSet Lattice
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- The order hypothesis says that membership of `d` in a final segment
forces any admissible `c` either strictly below `d` or into that same segment.
It is the usual linear-order/finality implication, at Boolean truth values. -/
theorem coinitial_of_proper_final_cover {K : Type*}
    (Γ : β) (A : bSet β → β) (F : K → bSet β → β)
    (lt : bSet β → bSet β → β)
    (hA : B_ext A) (hF : ∀ k, B_ext (F k))
    (hproper : ∀ k, Γ ≤ ⨆ c : bSet β, A c ⊓ (F k c)ᶜ)
    (hcover : ∀ d, Γ ⊓ A d ≤ ⨆ k, F k d)
    (hfinal : ∀ k c d, (Γ ⊓ A c) ⊓ (A d ⊓ F k d) ≤ lt c d ⊔ F k c) :
    ∃ c : K → bSet β, (∀ k, Γ ≤ A (c k)) ∧
      ∀ d, Γ ⊓ A d ≤ ⨆ k, lt (c k) d := by
  classical
  have hex (k : K) : ∃ c : bSet β, Γ ≤ A c ⊓ (F k c)ᶜ :=
    exists_convert (hproper k) (B_ext_inf hA (B_ext_neg (h := hF k)))
  choose c hc using hex
  refine ⟨c, fun k => (hc k).trans inf_le_left, ?_⟩
  intro d
  apply le_trans (le_inf le_rfl (hcover d))
  rw [inf_iSup_eq]
  apply iSup_le
  intro k
  apply le_iSup_of_le k
  have hcase : (Γ ⊓ A d) ⊓ F k d ≤ lt (c k) d ⊔ F k (c k) :=
    (le_inf
      (le_inf (inf_le_left.trans inf_le_left)
        ((inf_le_left.trans inf_le_left).trans ((hc k).trans inf_le_left)))
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans (hfinal k (c k) d)
  have hnot : (Γ ⊓ A d) ⊓ F k d ≤ (F k (c k))ᶜ :=
    (inf_le_left.trans inf_le_left).trans ((hc k).trans inf_le_right)
  have hboth := le_inf hcase hnot
  rw [inf_sup_right, inf_compl_eq_bot, sup_bot_eq] at hboth
  exact hboth.trans inf_le_left

end Scotts.Forcing
end Mod_Scotts_Forcing_BooleanFinalSegments

section Mod_Scotts_Forcing_DenseExtension
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Extending isomorphisms between dense positive subsets

An order isomorphism between order-dense sets of positive elements of complete Boolean
algebras extends uniquely to a complete Boolean isomorphism. This is the completion step
used for Cohen product presentations and coherent unions of finite-condition maps.
-/

namespace Scotts.Forcing

universe u v
variable {β : Type u} {γ : Type v} [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ]

/-- A set of nonzero elements that refines every nonzero Boolean value. -/
structure PositiveDense (s : Set β) : Prop where
  positive : ∀ a : s, (⊥ : β) < a.val
  dense : ∀ b : β, ⊥ < b → ∃ a : s, a.val ≤ b

private theorem inf_compl_pos {a b : β} (h : ¬a ≤ b) : ⊥ < a ⊓ bᶜ := by
  apply bot_lt_iff_ne_bot.mpr
  intro heq
  apply h
  calc
    a = a ⊓ b ⊔ a ⊓ bᶜ := sup_inf_inf_compl.symm
    _ = a ⊓ b := by rw [heq, sup_bot_eq]
    _ ≤ b := inf_le_right

theorem PositiveDense.le_iff {s : Set β} (hs : PositiveDense s) (b c : β) :
    b ≤ c ↔ ∀ a : s, a.val ≤ b → a.val ≤ c := by
  constructor
  · exact fun h _ ha => ha.trans h
  · intro h
    by_contra hbc
    obtain ⟨a, ha⟩ := hs.dense _ (inf_compl_pos hbc)
    have hac := h a (ha.trans inf_le_left)
    have habot : a.val ≤ ⊥ := by
      calc
        a.val ≤ c ⊓ cᶜ := le_inf hac (ha.trans inf_le_right)
        _ = ⊥ := inf_compl_eq_bot
    exact (not_le_of_gt (hs.positive a)) habot

theorem PositiveDense.ext {s : Set β} (hs : PositiveDense s) {b c : β}
    (h : ∀ a : s, a.val ≤ b ↔ a.val ≤ c) : b = c :=
  le_antisymm ((hs.le_iff b c).mpr fun a => (h a).mp)
    ((hs.le_iff c b).mpr fun a => (h a).mpr)

theorem PositiveDense.eq_iSup {s : Set β} (hs : PositiveDense s) (b : β) :
    b = ⨆ a : s, ⨆ (_ : a.val ≤ b), a.val := by
  apply le_antisymm
  · apply (hs.le_iff _ _).mpr
    intro a ha
    exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  · exact iSup_le fun a => iSup_le fun ha => ha

/-- Extend a dense partial isomorphism by taking joins of the images below each value. -/
noncomputable def denseExtension {s : Set β} {t : Set γ} (e : s ≃o t) (b : β) : γ :=
  ⨆ a : s, ⨆ (_ : a.val ≤ b), (e a).val

theorem denseExtension_monotone {s : Set β} {t : Set γ} (e : s ≃o t) :
    Monotone (denseExtension e) := by
  intro b c hbc
  exact iSup_le fun a => iSup_le fun ha =>
    le_iSup_of_le a (le_iSup_of_le (ha.trans hbc) le_rfl)

theorem denseExtension_apply {s : Set β} {t : Set γ} (e : s ≃o t) (a : s) :
    denseExtension e a.val = (e a).val := by
  apply le_antisymm
  · exact iSup_le fun b => iSup_le fun hb => e.monotone hb
  · exact le_iSup_of_le a (le_iSup_of_le le_rfl le_rfl)

theorem PositiveDense.map_disjoint {s : Set β} {t : Set γ}
    (hs : PositiveDense s) (ht : PositiveDense t) (e : s ≃o t) (a b : s)
    (hab : Disjoint a.val b.val) : Disjoint (e a).val (e b).val := by
  apply disjoint_iff.mpr
  apply le_antisymm _ bot_le
  by_contra h
  obtain ⟨c, hc⟩ := ht.dense _ (bot_lt_iff_ne_bot.mpr (fun heq => h heq.le))
  have hca : (e.symm c).val ≤ a.val := by
    change e.symm c ≤ a
    have h' : c ≤ e a := hc.trans inf_le_left
    simpa only [OrderIso.symm_apply_apply] using e.symm.monotone h'
  have hcb : (e.symm c).val ≤ b.val := by
    change e.symm c ≤ b
    have h' : c ≤ e b := hc.trans inf_le_right
    simpa only [OrderIso.symm_apply_apply] using e.symm.monotone h'
  have hc0 : (e.symm c).val ≤ ⊥ := (le_inf hca hcb).trans hab.le_bot
  exact (not_le_of_gt (hs.positive (e.symm c))) hc0

/-- A dense generator lies below the completed image exactly when its source lies below
the original value. Positivity and density rule out an extra collapse at completion. -/
theorem image_le_denseExtension_iff {s : Set β} {t : Set γ}
    (hs : PositiveDense s) (ht : PositiveDense t) (e : s ≃o t) (a : s) (b : β) :
    (e a).val ≤ denseExtension e b ↔ a.val ≤ b := by
  constructor
  · intro hab
    by_contra hn
    obtain ⟨d, hd⟩ := hs.dense _ (inf_compl_pos hn)
    have hda : (e d).val ≤ (e a).val := e.monotone (hd.trans inf_le_left)
    have hdisj : Disjoint (e d).val (denseExtension e b) := by
      apply disjoint_iSup₂_iff.mpr
      intro c hc
      apply hs.map_disjoint ht e d c
      apply disjoint_iff.mpr
      apply le_antisymm _ bot_le
      calc
        d.val ⊓ c.val ≤ bᶜ ⊓ b := inf_le_inf (hd.trans inf_le_right) hc
        _ = ⊥ := compl_inf_eq_bot
    exact (ne_of_gt (ht.positive (e d))) (hdisj.eq_bot_of_le (hda.trans hab))
  · intro ha
    exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)

theorem denseExtension_symm_apply {s : Set β} {t : Set γ}
    (hs : PositiveDense s) (ht : PositiveDense t) (e : s ≃o t) (b : β) :
    denseExtension e.symm (denseExtension e b) = b := by
  apply hs.ext
  intro a
  calc
    a.val ≤ denseExtension e.symm (denseExtension e b) ↔
        (e a).val ≤ denseExtension e b := by
      simpa only [OrderIso.symm_apply_apply] using
        image_le_denseExtension_iff ht hs e.symm (e a) (denseExtension e b)
    _ ↔ a.val ≤ b := image_le_denseExtension_iff hs ht e a b

/-- The unique complete Boolean isomorphism extending the given dense order isomorphism.
An order isomorphism of complete Boolean algebras preserves all Boolean operations and joins. -/
noncomputable def denseOrderIso {s : Set β} {t : Set γ}
    (hs : PositiveDense s) (ht : PositiveDense t) (e : s ≃o t) : β ≃o γ where
  toFun := denseExtension e
  invFun := denseExtension e.symm
  left_inv := denseExtension_symm_apply hs ht e
  right_inv := by
    intro b
    simpa only [OrderIso.symm_symm] using denseExtension_symm_apply ht hs e.symm b
  map_rel_iff' := by
    intro b c
    change denseExtension e b ≤ denseExtension e c ↔ b ≤ c
    constructor
    · intro h
      have h' := denseExtension_monotone e.symm h
      simpa only [denseExtension_symm_apply hs ht e] using h'
    · intro h
      exact denseExtension_monotone e h

@[simp] theorem denseOrderIso_apply {s : Set β} {t : Set γ}
    (hs : PositiveDense s) (ht : PositiveDense t) (e : s ≃o t) (a : s) :
    denseOrderIso hs ht e a.val = (e a).val := denseExtension_apply e a

theorem denseOrderIso_unique {s : Set β} {t : Set γ}
    (hs : PositiveDense s) (ht : PositiveDense t) (e : s ≃o t) (f : β ≃o γ)
    (hf : ∀ a : s, f a.val = (e a).val) : f = denseOrderIso hs ht e := by
  apply OrderIso.ext
  funext b
  calc
    f b = f (⨆ a : s, ⨆ (_ : a.val ≤ b), a.val) := congrArg f (hs.eq_iSup b)
    _ = ⨆ a : s, ⨆ (_ : a.val ≤ b), (e a).val := by
      simp only [OrderIso.map_iSup, hf]
    _ = denseOrderIso hs ht e b := rfl

end Scotts.Forcing
end Mod_Scotts_Forcing_DenseExtension

section Mod_Scotts_Forcing_FiniteCheck
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Finite check-name sets acquire no new subsets, proved in actual Boolean semantics. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.FiniteCheck

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

theorem le_of_locally_le {a b : β}
    (h : ∀ Γ : β, ⊥ < Γ → Γ ≤ a → ∃ Δ : β, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ b) : a ≤ b := by
  have hz : a ⊓ bᶜ ≤ ⊥ := by
    by_contra hn
    obtain ⟨Δ, hΔ, hle, hb⟩ := h (a ⊓ bᶜ) (bot_lt_iff_not_le_bot.mpr hn) inf_le_left
    exact (not_lt_of_ge (bv_absurd b hb (hle.trans inf_le_right))) hΔ
  calc
    a = a ⊓ b ⊔ a ⊓ bᶜ := sup_inf_inf_compl.symm
    _ ≤ b := sup_le inf_le_right (hz.trans bot_le)

private theorem decide_one (b : β) {Γ : β} (hΓ : ⊥ < Γ) :
    ∃ Δ : β, ⊥ < Δ ∧ Δ ≤ Γ ∧ (Δ ≤ b ∨ Δ ≤ bᶜ) := by
  by_cases h : ⊥ < Γ ⊓ b
  · exact ⟨Γ ⊓ b, h, inf_le_left, Or.inl inf_le_right⟩
  · refine ⟨Γ, hΓ, le_rfl, Or.inr ?_⟩
    apply le_compl_iff_disjoint_left.mpr
    have hz : Γ ⊓ b ≤ ⊥ := by
      by_contra hn
      exact h (bot_lt_iff_not_le_bot.mpr hn)
    exact disjoint_iff_inf_le.mpr (by simpa only [inf_comm] using hz)

private theorem decide_fin : ∀ {n : ℕ} (b : Fin n → β) {Γ : β}, ⊥ < Γ →
    ∃ Δ : β, ⊥ < Δ ∧ Δ ≤ Γ ∧ ∀ i, Δ ≤ b i ∨ Δ ≤ (b i)ᶜ
  | 0, _, Γ, hΓ => ⟨Γ, hΓ, le_rfl, fun i => Fin.elim0 i⟩
  | n + 1, b, Γ, hΓ => by
    obtain ⟨Δ, hΔ, hle, hd⟩ := decide_one (b 0) hΓ
    obtain ⟨Θ, hΘ, hΘΔ, ht⟩ := decide_fin (b ∘ Fin.succ) hΔ
    refine ⟨Θ, hΘ, hΘΔ.trans hle, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ht j) i
    exact hd.imp hΘΔ.trans hΘΔ.trans

theorem exists_finite_decision {ι : Type u} [Finite ι] (b : ι → β) {Γ : β} (hΓ : ⊥ < Γ) :
    ∃ Δ : β, ⊥ < Δ ∧ Δ ≤ Γ ∧ ∀ i, Δ ≤ b i ∨ Δ ≤ (b i)ᶜ := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨Δ, hΔ, hle, hd⟩ := decide_fin (b ∘ (Fintype.equivFin ι).symm) hΓ
  refine ⟨Δ, hΔ, hle, fun i => ?_⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hd ((Fintype.equivFin ι) i)

/-- A subset of a finite check set is a particular ground subset on a stronger condition. -/
theorem exists_local_check_subset (a : PSet.{u}) [Finite a.Type] (x : bSet β)
    {Γ : β} (hΓ : ⊥ < Γ) (hs : Γ ≤ x ⊆ᴮ check a) :
    ∃ (s : PSet.{u}) (Δ : β), s ⊆ a ∧ ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ x =ᴮ check s := by
  classical
  obtain ⟨Δ, hΔ, hle, hd⟩ := exists_finite_decision
    (fun i : a.Type => check (a.Func i) ∈ᴮ x) hΓ
  let s : Set a.Type := {i | Δ ≤ check (a.Func i) ∈ᴮ x}
  let c : PSet.{u} := .mk s (fun i => a.Func i.val)
  have hca : c ⊆ a := fun i => ⟨i.val, PSet.Equiv.refl _⟩
  refine ⟨c, Δ, hca, hΔ, hle, ?_⟩
  apply mem_ext
  · apply le_iInf
    intro z
    rw [← deduction]
    have hz : Δ ⊓ (z ∈ᴮ x) ≤ ⨆ i : a.Type, z =ᴮ check (a.Func i) := by
      have hz := mem_of_mem_subset (inf_le_left.trans (hle.trans hs))
        (show Δ ⊓ (z ∈ᴮ x) ≤ z ∈ᴮ x from inf_le_right)
      have hm : (z ∈ᴮ (check a : bSet β)) = ⨆ i : a.Type, z =ᴮ check (a.Func i) := by
        rw [check_unfold]
        change (⨆ i : a.Type, ⊤ ⊓ z =ᴮ check (a.Func i)) = _
        simp only [top_inf_eq]
      exact hz.trans_eq hm
    calc
      Δ ⊓ (z ∈ᴮ x) ≤ (⨆ i : a.Type, z =ᴮ check (a.Func i)) ⊓ (Δ ⊓ (z ∈ᴮ x)) :=
        le_inf hz le_rfl
      _ = ⨆ i : a.Type, (z =ᴮ check (a.Func i)) ⊓ (Δ ⊓ (z ∈ᴮ x)) := iSup_inf_eq _ _
      _ ≤ z ∈ᴮ check c := by
        apply iSup_le
        intro i
        by_cases hi : i ∈ s
        · exact subst_congr_mem_left' (bv_symm inf_le_left)
            (mem_check_of_mem (x := c) (i := ⟨i, hi⟩))
        · have hn : Δ ≤ (check (a.Func i) ∈ᴮ x)ᶜ := (hd i).resolve_left hi
          exact (bv_absurd _
            (subst_congr_mem_left' inf_le_left (inf_le_right.trans inf_le_right))
            (inf_le_right.trans (inf_le_left.trans hn))).trans bot_le
  · rw [← bounded_forall (h_congr := B_ext_mem_left)]
    rw [check_unfold]
    change Δ ≤ ⨅ i : s, imp ⊤ (check (a.Func i.val) ∈ᴮ x)
    apply le_iInf
    intro i
    rw [top_imp]
    exact i.property

/-- No new subsets of a finite check set: the equality is at the top Boolean value. -/
theorem powerset_check (a : PSet.{u}) [Finite a.Type] :
    (⊤ : β) ≤ bv_powerset (check a) =ᴮ check (PSet.powerset a) := by
  rw [eq_iff_subset_subset]
  apply le_inf
  · rw [subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction]
    apply le_of_locally_le
    intro Γ hΓ hle
    obtain ⟨s, Δ, hs, hΔ, hΔΓ, he⟩ := exists_local_check_subset a x hΓ
      (mem_powerset_iff.mp (hle.trans inf_le_right))
    refine ⟨Δ, hΔ, hΔΓ, ?_⟩
    exact subst_congr_mem_left' (bv_symm he) (check_mem (PSet.mem_powerset.mpr hs))
  · exact check_powerset_subset_powerset a

end Scotts.Forcing.FiniteCheck
end Mod_Scotts_Forcing_FiniteCheck

section Mod_Scotts_Forcing_MixedHomomorphism
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Pasting two actual complete Boolean homomorphisms along a Boolean
partition. The result remains a complete homomorphism and agrees with each
original map on its part of the partition. -/

namespace Scotts.Forcing

universe u v
variable {β : Type u} {γ : Type v}
  [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ]

def mixedHomValue (p : γ) (j k : CompleteLatticeHom β γ) (b : β) : γ :=
  (p ⊓ j b) ⊔ (pᶜ ⊓ k b)

theorem mixedHomValue_mono (p : γ) (j k : CompleteLatticeHom β γ) :
    Monotone (mixedHomValue p j k) := fun _ _ h =>
  sup_le_sup (inf_le_inf_left _ (OrderHomClass.monotone j h))
    (inf_le_inf_left _ (OrderHomClass.monotone k h))

@[simp] theorem inf_mixedHomValue (p : γ) (j k : CompleteLatticeHom β γ) (b : β) :
    p ⊓ mixedHomValue p j k b = p ⊓ j b := by
  simp only [mixedHomValue, inf_sup_left, ← inf_assoc, inf_idem, inf_compl_eq_bot,
    bot_inf_eq, sup_bot_eq]

@[simp] theorem compl_inf_mixedHomValue (p : γ) (j k : CompleteLatticeHom β γ) (b : β) :
    pᶜ ⊓ mixedHomValue p j k b = pᶜ ⊓ k b := by
  simp only [mixedHomValue, inf_sup_left, ← inf_assoc, inf_idem, compl_inf_eq_bot,
    bot_inf_eq, bot_sup_eq]

def mixedHom (p : γ) (j k : CompleteLatticeHom β γ) : CompleteLatticeHom β γ where
  toFun := mixedHomValue p j k
  map_sSup' := by
    intro A
    apply le_antisymm
    · change (p ⊓ j (sSup A)) ⊔ (pᶜ ⊓ k (sSup A)) ≤ _
      rw [sSup_eq_iSup', map_iSup, map_iSup, inf_iSup_eq, inf_iSup_eq]
      apply sup_le
      · apply iSup_le
        intro a
        exact le_sup_left.trans (le_sSup (Set.mem_image_of_mem _ a.property))
      · apply iSup_le
        intro a
        exact le_sup_right.trans (le_sSup (Set.mem_image_of_mem _ a.property))
    · apply sSup_le
      rintro _ ⟨a, ha, rfl⟩
      exact mixedHomValue_mono p j k (le_sSup ha)
  map_sInf' := by
    intro A
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨a, ha, rfl⟩
      exact mixedHomValue_mono p j k (sInf_le ha)
    · let c := sInf (mixedHomValue p j k '' A)
      have hleft : p ⊓ c ≤ j (sInf A) := by
        rw [map_sInf]
        apply le_sInf
        rintro _ ⟨a, ha, rfl⟩
        have hca : c ≤ mixedHomValue p j k a := sInf_le (Set.mem_image_of_mem _ ha)
        exact (inf_le_inf_left p hca).trans ((inf_mixedHomValue p j k a).le.trans inf_le_right)
      have hright : pᶜ ⊓ c ≤ k (sInf A) := by
        rw [map_sInf]
        apply le_sInf
        rintro _ ⟨a, ha, rfl⟩
        have hca : c ≤ mixedHomValue p j k a := sInf_le (Set.mem_image_of_mem _ ha)
        exact (inf_le_inf_left pᶜ hca).trans ((compl_inf_mixedHomValue p j k a).le.trans inf_le_right)
      calc
        c = (p ⊓ c) ⊔ (pᶜ ⊓ c) := by rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
        _ ≤ (p ⊓ j (sInf A)) ⊔ (pᶜ ⊓ k (sInf A)) :=
          sup_le_sup (le_inf inf_le_left hleft) (le_inf inf_le_left hright)

@[simp] theorem mixedHom_apply (p : γ) (j k : CompleteLatticeHom β γ) (b : β) :
    mixedHom p j k b = (p ⊓ j b) ⊔ (pᶜ ⊓ k b) := rfl

theorem mixedHom_agrees (p : γ) (j k : CompleteLatticeHom β γ) (b : β) :
    p ⊓ mixedHom p j k b = p ⊓ j b := inf_mixedHomValue p j k b

theorem mixedHom_common (p : γ) (j k : CompleteLatticeHom β γ) (b : β) (h : j b = k b) :
    mixedHom p j k b = j b := by
  rw [mixedHom_apply, ← h, ← inf_sup_right, sup_compl_eq_top, top_inf_eq]

/-- A faithful second branch makes the whole pasted presentation injective.
The premise is local order reflection only on that branch. -/
theorem mixedHom_injective (p : γ) (j k : CompleteLatticeHom β γ)
    (hk : ∀ a b : β, pᶜ ⊓ k a = pᶜ ⊓ k b → a = b) :
    Function.Injective (mixedHom p j k) := by
  intro a b hab
  apply hk a b
  have h := congrArg (fun c => pᶜ ⊓ c) hab
  change pᶜ ⊓ mixedHomValue p j k a = pᶜ ⊓ mixedHomValue p j k b at h
  simpa only [compl_inf_mixedHomValue] using h

end Scotts.Forcing
end Mod_Scotts_Forcing_MixedHomomorphism

section Mod_Scotts_Forcing_NativeRenaming
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Capture-free variable renaming for native bounded Flypitch formulas. -/

open Fol
open scoped Flypitch

namespace Scotts.Forcing.NativeRenaming

universe u v
variable {L : Language.{u}}

def lift {n m} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (f i).succ)

def term : ∀ {n l}, bounded_preterm L n l → ∀ {m}, (Fin n → Fin m) → bounded_preterm L m l
  | _, _, .bd_var i, _, f => .bd_var (f i)
  | _, _, .bd_func F, _, _ => .bd_func F
  | _, _, .bd_app t s, _, f => .bd_app (term t f) (term s f)

def formula : ∀ {n l}, bounded_preformula L n l → ∀ {m}, (Fin n → Fin m) →
    bounded_preformula L m l
  | _, _, .bd_falsum, _, _ => .bd_falsum
  | _, _, .bd_equal t s, _, f => .bd_equal (term t f) (term s f)
  | _, _, .bd_rel R, _, _ => .bd_rel R
  | _, _, .bd_apprel φ t, _, f => .bd_apprel (formula φ f) (term t f)
  | _, _, .bd_imp φ ψ, _, f => .bd_imp (formula φ f) (formula ψ f)
  | _, _, .bd_all φ, _, f => .bd_all (formula φ (lift f))

variable {β : Type v} [CompleteBooleanAlgebra β] {S : bStructure L β}

theorem term_realize : ∀ {n l} (t : bounded_preterm L n l) {m} (f : Fin n → Fin m)
    (v : DVec S m) (w : DVec S n) (xs : DVec S l),
    (∀ i : Fin n, v.nth (f i).val (f i).isLt = w.nth i.val i.isLt) →
    boolean_realize_bounded_term v (term t f) xs = boolean_realize_bounded_term w t xs
  | _, _, .bd_var i, _, f, v, w, _, h => by
      simpa only [term, boolean_realize_bounded_term] using h i
  | _, _, .bd_func _, _, _, _, _, _, _ => by
      simp only [term, boolean_realize_bounded_term]
  | _, _, .bd_app t s, _, f, v, w, xs, h => by
      simp only [term, boolean_realize_bounded_term, term_realize s f v w .nil h]
      exact term_realize t f v w _ h

theorem formula_realize : ∀ {n l} (φ : bounded_preformula L n l) {m} (f : Fin n → Fin m)
    (v : DVec S m) (w : DVec S n) (xs : DVec S l),
    (∀ i : Fin n, v.nth (f i).val (f i).isLt = w.nth i.val i.isLt) →
    boolean_realize_bounded_formula v (formula φ f) xs = boolean_realize_bounded_formula w φ xs
  | _, _, .bd_falsum, _, _, _, _, _, _ => rfl
  | _, _, .bd_equal t s, _, f, v, w, _, h => by
      simp only [formula, boolean_realize_bounded_formula,
        term_realize t f v w .nil h, term_realize s f v w .nil h]
  | _, _, .bd_rel _, _, _, _, _, _, _ => rfl
  | _, _, .bd_apprel φ t, _, f, v, w, xs, h => by
      simp only [formula, boolean_realize_bounded_formula, term_realize t f v w .nil h]
      exact formula_realize φ f v w _ h
  | _, _, .bd_imp φ ψ, _, f, v, w, xs, h => by
      simp only [formula, boolean_realize_bounded_formula,
        formula_realize φ f v w xs h, formula_realize ψ f v w xs h]
  | _, _, .bd_all φ, _, f, v, w, xs, h => by
      apply iInf_congr
      intro x
      apply formula_realize φ (lift f) (.cons x v) (.cons x w) xs
      intro i
      refine Fin.cases rfl (fun j => ?_) i
      exact h j

end Scotts.Forcing.NativeRenaming
end Mod_Scotts_Forcing_NativeRenaming

section Mod_Scotts_Forcing_PrincipalHomomorphism
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A locally surjective complete Boolean homomorphism restricts to an actual
isomorphism of principal ideals. Its kernel is proved principal from completeness;
neither injectivity nor an isomorphism is assumed. -/

namespace Scotts.Forcing

universe u v
variable {β : Type u} {γ : Type v} [CompleteBooleanAlgebra β] [CompleteBooleanAlgebra γ]

noncomputable def localHomKernel (j : CompleteLatticeHom β γ) (p : γ) : β :=
  sSup {b : β | p ⊓ j b = ⊥}

theorem localHomKernel_eq_bot (j : CompleteLatticeHom β γ) (p : γ) :
    p ⊓ j (localHomKernel j p) = ⊥ := by
  simp only [localHomKernel, sSup_eq_iSup, map_iSup, inf_iSup_eq]
  apply le_antisymm _ bot_le
  apply iSup_le
  intro b
  apply iSup_le
  intro hb
  exact hb.le

theorem localHom_eq_bot_iff (j : CompleteLatticeHom β γ) (p : γ) (b : β) :
    p ⊓ j b = ⊥ ↔ b ≤ localHomKernel j p := by
  constructor
  · intro h
    exact le_sSup h
  · intro h
    apply le_antisymm _ bot_le
    calc
      p ⊓ j b ≤ p ⊓ j (localHomKernel j p) := inf_le_inf_left p (OrderHomClass.monotone j h)
      _ = ⊥ := localHomKernel_eq_bot j p

theorem localHom_kernel_compl (j : CompleteLatticeHom β γ) (p : γ) :
    p ⊓ j (localHomKernel j p)ᶜ = p := by
  rw [map_compl']
  apply inf_eq_left.mpr
  exact disjoint_compl_right_iff.mp (by
    simpa only [compl_compl] using
      (disjoint_iff.mpr (localHomKernel_eq_bot j p) : Disjoint p (j (localHomKernel j p))))

theorem localHom_restrict_support (j : CompleteLatticeHom β γ) (p : γ) (b : β) :
    p ⊓ j (b ⊓ (localHomKernel j p)ᶜ) = p ⊓ j b := by
  calc
    p ⊓ j (b ⊓ (localHomKernel j p)ᶜ) =
        (p ⊓ j b) ⊓ (p ⊓ j (localHomKernel j p)ᶜ) := by
      rw [map_inf]
      ac_rfl
    _ = (p ⊓ j b) ⊓ p := by rw [localHom_kernel_compl]
    _ = p ⊓ j b := inf_eq_left.mpr inf_le_left

theorem localHom_le_iff (j : CompleteLatticeHom β γ) (p : γ) (a b : β)
    (ha : a ≤ (localHomKernel j p)ᶜ) :
    p ⊓ j a ≤ p ⊓ j b ↔ a ≤ b := by
  constructor
  · intro h
    have hz : p ⊓ j (a ⊓ bᶜ) = ⊥ := by
      apply le_antisymm _ bot_le
      rw [map_inf, map_compl', ← inf_assoc]
      calc
        (p ⊓ j a) ⊓ (j b)ᶜ ≤ j b ⊓ (j b)ᶜ :=
          inf_le_inf_right _ (h.trans inf_le_right)
        _ = ⊥ := inf_compl_eq_bot
    have hker := (localHom_eq_bot_iff j p (a ⊓ bᶜ)).mp hz
    have hzero : a ⊓ bᶜ ≤ ⊥ := by
      calc
        a ⊓ bᶜ ≤ localHomKernel j p ⊓ (localHomKernel j p)ᶜ :=
          le_inf hker (inf_le_left.trans ha)
        _ = ⊥ := inf_compl_eq_bot
    exact disjoint_compl_right_iff.mp (disjoint_iff.mpr (le_bot_iff.mp hzero))
  · intro h
    exact inf_le_inf_left p (OrderHomClass.monotone j h)

/-- Local surjectivity supplies precisely the local principal-ideal isomorphism.
The map on the supported ideal is the original Boolean homomorphism below `p`. -/
theorem exists_principal_iso_of_local_surjective (j : CompleteLatticeHom β γ) (p : γ)
    (hsurj : ∀ c : γ, c ≤ p → ∃ b : β, p ⊓ j b = c) :
    ∃ d : β, ∃ e : Set.Iic d ≃o Set.Iic p,
      ∀ b : Set.Iic d, (e b).val = p ⊓ j b.val := by
  classical
  let d := (localHomKernel j p)ᶜ
  let f : Set.Iic d → Set.Iic p := fun b => ⟨p ⊓ j b.val, inf_le_left⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hab' : p ⊓ j a.val = p ⊓ j b.val := congrArg Subtype.val hab
      exact le_antisymm ((localHom_le_iff j p _ _ a.property).mp hab'.le)
        ((localHom_le_iff j p _ _ b.property).mp hab'.ge)
    · intro c
      obtain ⟨b, hb⟩ := hsurj c.val c.property
      refine ⟨⟨b ⊓ d, inf_le_right⟩, Subtype.ext ?_⟩
      change p ⊓ j (b ⊓ (localHomKernel j p)ᶜ) = c.val
      rw [localHom_restrict_support, hb]
  let e : Set.Iic d ≃o Set.Iic p :=
    { Equiv.ofBijective f hf with
      map_rel_iff' := by
        intro a b
        change p ⊓ j a.val ≤ p ⊓ j b.val ↔ a.val ≤ b.val
        exact localHom_le_iff j p _ _ a.property }
  exact ⟨d, e, fun _ => rfl⟩

end Scotts.Forcing
end Mod_Scotts_Forcing_PrincipalHomomorphism

section Mod_Scotts_Forcing_ProductAlgebra
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The actual regular-open algebra of a product space. Continuous open
projections induce complete Boolean homomorphisms; arbitrary joins, arbitrary
meets, and complements are checked directly on regular-open sets. -/

namespace Scotts.Forcing.ProductAlgebra

open Set Flypitch Flypitch.Regular Flypitch.RegularOpens

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem preimage_regular (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (U : RegularOpens Y) : IsRegularOpen (f ⁻¹' U.val) := by
  unfold IsRegularOpen
  rw [← ho.preimage_closure_eq_closure_preimage hf,
    ← ho.preimage_interior_eq_interior_preimage hf, ← U.property]

noncomputable def openPreimage (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (U : RegularOpens Y) : RegularOpens X :=
  ⟨f ⁻¹' U.val, preimage_regular f hf ho U⟩

theorem preimage_perp (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f) (U : Set Y) :
    f ⁻¹' Uᵖ = (f ⁻¹' U)ᵖ := by
  simp only [perp_unfold, preimage_compl,
    ho.preimage_closure_eq_closure_preimage hf]

theorem openPreimage_iSup {J : Type w} (f : X → Y) (hf : Continuous f)
    (ho : IsOpenMap f) (U : J → RegularOpens Y) :
    openPreimage f hf ho (⨆ j, U j) = ⨆ j, openPreimage f hf ho (U j) := by
  apply Subtype.ext
  change f ⁻¹' (⨆ j, U j).val = (⨆ j, openPreimage f hf ho (U j)).val
  rw [fst_iSup, fst_iSup, preimage_perp f hf ho, preimage_perp f hf ho, preimage_iUnion]
  rfl

theorem openPreimage_iInf {J : Type w} (f : X → Y) (hf : Continuous f)
    (ho : IsOpenMap f) (U : J → RegularOpens Y) :
    openPreimage f hf ho (⨅ j, U j) = ⨅ j, openPreimage f hf ho (U j) := by
  apply Subtype.ext
  change f ⁻¹' (⨅ j, U j).val = (⨅ j, openPreimage f hf ho (U j)).val
  rw [fst_iInf, fst_iInf, preimage_perp f hf ho, preimage_perp f hf ho, preimage_iInter]
  rfl

theorem openPreimage_compl (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (U : RegularOpens Y) : openPreimage f hf ho Uᶜ = (openPreimage f hf ho U)ᶜ := by
  apply Subtype.ext
  exact preimage_perp f hf ho U.val

noncomputable def openPreimageHom (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f) :
    CompleteLatticeHom (RegularOpens Y) (RegularOpens X) where
  toFun := openPreimage f hf ho
  map_sSup' U := by
    rw [sSup_eq_iSup', sSup_image']
    exact openPreimage_iSup f hf ho _
  map_sInf' U := by
    rw [sInf_eq_iInf', sInf_image']
    exact openPreimage_iInf f hf ho _

theorem openPreimageHom_injective (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (hs : Function.Surjective f) : Function.Injective (openPreimageHom f hf ho) := by
  intro U V he
  apply Subtype.ext
  exact hs.preimage_injective (congrArg Subtype.val he)

abbrev Algebra (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :=
  RegularOpens (X × Y)

noncomputable def leftHom : CompleteLatticeHom (RegularOpens X) (Algebra X Y) :=
  openPreimageHom Prod.fst continuous_fst isOpenMap_fst

noncomputable def rightHom : CompleteLatticeHom (RegularOpens Y) (Algebra X Y) :=
  openPreimageHom Prod.snd continuous_snd isOpenMap_snd

@[simp] theorem leftHom_val (U : RegularOpens X) :
    (leftHom (Y := Y) U).val = Prod.fst ⁻¹' U.val := rfl

@[simp] theorem rightHom_val (V : RegularOpens Y) :
    (rightHom (X := X) V).val = Prod.snd ⁻¹' V.val := rfl

theorem leftHom_injective [Nonempty Y] : Function.Injective (leftHom (X := X) (Y := Y)) :=
  openPreimageHom_injective _ _ _ (fun x => ⟨(x, Classical.choice inferInstance), rfl⟩)

theorem rightHom_injective [Nonempty X] : Function.Injective (rightHom (X := X) (Y := Y)) :=
  openPreimageHom_injective _ _ _ (fun y => ⟨(Classical.choice inferInstance, y), rfl⟩)

@[simp] theorem leftHom_compl (U : RegularOpens X) :
    leftHom (Y := Y) Uᶜ = (leftHom (Y := Y) U)ᶜ :=
  openPreimage_compl _ continuous_fst isOpenMap_fst U

@[simp] theorem rightHom_compl (V : RegularOpens Y) :
    rightHom (X := X) Vᶜ = (rightHom (X := X) V)ᶜ :=
  openPreimage_compl _ continuous_snd isOpenMap_snd V

noncomputable def rectangle (U : RegularOpens X) (V : RegularOpens Y) : Algebra X Y :=
  leftHom U ⊓ rightHom V

@[simp] theorem rectangle_val (U : RegularOpens X) (V : RegularOpens Y) :
    (rectangle U V).val = U.val ×ˢ V.val := rfl

theorem rectangle_pos_iff [Nonempty X] [Nonempty Y]
    (U : RegularOpens X) (V : RegularOpens Y) :
    ⊥ < rectangle U V ↔ ⊥ < U ∧ ⊥ < V := by
  rw [bot_lt_iff, bot_lt_iff, bot_lt_iff, rectangle_val]
  exact Set.prod_nonempty_iff

/-- Every point of a regular open set lies in a regular-open rectangle
contained in it. The factors are regularizations of ordinary open neighborhoods. -/
theorem exists_rectangle_neighbourhood (b : Algebra X Y) (z : X × Y) (hz : z ∈ b.val) :
    ∃ U : RegularOpens X, ∃ V : RegularOpens Y,
      z ∈ (rectangle U V).val ∧ rectangle U V ≤ b := by
  obtain ⟨U, V, hU, hzU, hV, hzV, hUV⟩ := mem_nhds_prod_iff'.mp
    ((isOpen_of_isRegularOpen b.property).mem_nhds hz)
  let a : RegularOpens X := ⟨Uᵖᵖ, isRegularOpen_p_p⟩
  let c : RegularOpens Y := ⟨Vᵖᵖ, isRegularOpen_p_p⟩
  have hprod : (rectangle a c).val = Flypitch.perp (Flypitch.perp (U ×ˢ V)) := by
    change (Flypitch.perp (Flypitch.perp U)) ×ˢ (Flypitch.perp (Flypitch.perp V)) =
      Flypitch.perp (Flypitch.perp (U ×ˢ V))
    simp only [p_p_eq_int_cl, closure_prod_eq, interior_prod_eq]
  refine ⟨a, c, ?_, ?_⟩
  · rw [hprod, p_p_eq_int_cl]
    exact ((hU.prod hV).subset_interior_iff.mpr subset_closure) ⟨hzU, hzV⟩
  · change (rectangle a c).val ⊆ b.val
    rw [hprod]
    exact isRegularOpen_stable_subset b.property hUV

theorem exists_positive_rectangle_below [Nonempty X] [Nonempty Y]
    (b : Algebra X Y) (hb : ⊥ < b) :
    ∃ U : RegularOpens X, ∃ V : RegularOpens Y,
      (⊥ < U) ∧ (⊥ < V) ∧ rectangle U V ≤ b := by
  obtain ⟨z, hz⟩ := bot_lt_iff.mp hb
  obtain ⟨U, V, hzUV, hUV⟩ := exists_rectangle_neighbourhood b z hz
  have hp := (rectangle_pos_iff U V).mp (bot_lt_iff.mpr ⟨z, hzUV⟩)
  exact ⟨U, V, hp.1, hp.2, hUV⟩

theorem eq_iSup_rectangles (b : Algebra X Y) :
    b = ⨆ p : {p : RegularOpens X × RegularOpens Y // rectangle p.1 p.2 ≤ b},
      rectangle p.val.1 p.val.2 := by
  apply le_antisymm
  · intro z hz
    obtain ⟨U, V, hzUV, hUV⟩ := exists_rectangle_neighbourhood b z hz
    exact (le_iSup (fun p : {p : RegularOpens X × RegularOpens Y // rectangle p.1 p.2 ≤ b} =>
      rectangle p.val.1 p.val.2) ⟨(U, V), hUV⟩) hzUV
  · exact iSup_le fun p => p.property

end Scotts.Forcing.ProductAlgebra
end Mod_Scotts_Forcing_ProductAlgebra


