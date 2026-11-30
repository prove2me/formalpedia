-- Prove2me | Definitions.hex_de.hex_ee.Def_definable_saturated_flypitch_07
-- name    : definable_saturated_flypitch_07
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:51:42.301453+00:00
-- url     : https://prove2.me/theorems/deee2f61-7daa-53c9-aa67-ea330c868d10
-- title:
--   Definable saturated arithmetic: Flypitch4 Boolean-valued forcing supplement (07)
-- statement:
--   Supplementary Boolean-valued set theory and forcing lemmas from `Flypitch4` (not already present in `Def_CH_Cohen_Library01`–`10`) required for the relative consistency of CH with a parameter-free definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   This bundle extends `Def_CH_Cohen_Library10` with declarations from: Flypitch4.CantorSpace, Flypitch4.Collapse.
--
--   **Formalization Note.** Ported under Apache-2.0 from Jesse Han and Floris van Doorn's Flypitch, Ian Klatzco's Lean 4 port, and Elliot Glazer's `erdos501` (`218d1c1e46f77d4db80e566d1721782e85b94a17`).
-- source:
--   https://github.com/elliotglazer/erdos501/tree/218d1c1e46f77d4db80e566d1721782e85b94a17/Flypitch4

import Definitions.hex_57.hex_c8.Def_CH_Cohen_Library10
import Definitions.hex_a5.hex_8c.Def_definable_saturated_flypitch_06
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Flypitch4_CantorSpace
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/cantor_space.lean (446 lines). -/


open Set TopologicalSpace

universe u v

/-! ## Global topology on `Set α` -/

/-! ## CantorSpace namespace -/

namespace CantorSpace

variable {α : Type u}

/-- `generateFrom (opensOver a)` is coarser than `τ a` (they are actually equal). -/
lemma τ_le_opensOver (a : α) : generateFrom (opensOver a) ≤ τ a := by
  rw [TopologicalSpace.le_def]
  intro s hs
  rw [@isOpen_induced_iff] at hs
  obtain ⟨U, hU_open, hU_eq⟩ := hs
  subst hU_eq
  have ha_true : (fun S : Set α => a ∈ S) ⁻¹' {True} = principalOpen a := by
    ext S; simp [principalOpen]
  have ha_false : (fun S : Set α => a ∈ S) ⁻¹' {False} = coPrincipalOpen a := by
    ext S; simp [coPrincipalOpen]
  have hU : U = ∅ ∨ U = {True} ∨ U = {False} ∨ U = Set.univ := by
    rcases Classical.em (True ∈ U) with hT | hT <;> rcases Classical.em (False ∈ U) with hF | hF
    · right; right; right
      ext p; simp only [Set.mem_univ, iff_true]
      rcases Classical.em p with hp | hp
      · rwa [eq_true hp]
      · rwa [eq_false hp]
    · right; left
      ext p; simp only [Set.mem_singleton_iff]
      rcases Classical.em p with hp | hp
      · rw [eq_true hp]; exact ⟨fun _ => rfl, fun _ => hT⟩
      · rw [eq_false hp]; exact ⟨fun h => absurd h hF, fun h => absurd h (by simp)⟩
    · right; right; left
      ext p; simp only [Set.mem_singleton_iff]
      rcases Classical.em p with hp | hp
      · rw [eq_true hp]; exact ⟨fun h => absurd h hT, fun h => absurd h (by simp)⟩
      · rw [eq_false hp]; exact ⟨fun _ => rfl, fun _ => hF⟩
    · left
      ext p; simp only [Set.mem_empty_iff_false, iff_false]
      rcases Classical.em p with hp | hp
      · rwa [eq_true hp]
      · rwa [eq_false hp]
  rcases hU with rfl | rfl | rfl | rfl
  · have : (fun S : Set α => a ∈ S) ⁻¹' (∅ : Set Prop) = ∅ := Set.preimage_empty
    rw [this]; exact @isOpen_empty _ (generateFrom _)
  · rw [ha_true]; exact isOpen_generateFrom_of_mem (by simp [opensOver])
  · rw [ha_false]; exact isOpen_generateFrom_of_mem (by simp [opensOver])
  · have : (fun S : Set α => a ∈ S) ⁻¹' (Set.univ : Set Prop) = Set.univ := Set.preimage_univ
    rw [this]; exact @isOpen_univ _ (generateFrom _)

lemma product_topology_generate_from :
    (product_topology : TopologicalSpace (Set α)) = generateFrom (⋃ a : α, opensOver a) := by
  have hτ : ∀ a : α, τ a = generateFrom (opensOver a) := fun a =>
    le_antisymm (opensOver_le_τ a) (τ_le_opensOver a)
  show Pi.topologicalSpace = generateFrom (⋃ a : α, opensOver a)
  have hpi : Pi.topologicalSpace = ⨅ a : α, τ a := rfl
  have hτeq : ⨅ a : α, τ a = ⨅ a : α, generateFrom (opensOver a) :=
    congrArg iInf (funext hτ)
  rw [hpi, hτeq, generateFrom_iUnion]

lemma ins₁_out₂_disjoint [DecidableEq α] {x : Set α}
    {p_ins₁ p_out₁ p_ins₂ p_out₂ : Finset α}
    (H_mem₁ : x ∈ p_ins₁.inf principalOpen ∩ p_out₁.inf coPrincipalOpen)
    (H_mem₂ : x ∈ p_ins₂.inf principalOpen ∩ p_out₂.inf coPrincipalOpen)
    (H_disjoint₁ : Disjoint p_ins₁ p_out₁)
    (H_disjoint₂ : Disjoint p_ins₂ p_out₂)
    {a : α} (Ha_left : a ∈ p_ins₁) (Ha_right : a ∈ p_out₂) : False := by
  rw [← principalOpenFinset_eq_inter, ← coPrincipalOpenFinset_eq_inter] at H_mem₁ H_mem₂
  have hmem₁ := (Set.mem_inter_iff _ _ _).mp H_mem₁
  have hmem₂ := (Set.mem_inter_iff _ _ _).mp H_mem₂
  exact hmem₂.2 Ha_right (hmem₁.1 Ha_left)

lemma univ_mem_standardBasis : Set.univ ∈ @standardBasis α := by
  simp only [standardBasis, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
  left
  exact ⟨∅, ∅, by simp [Finset.inf_empty], by simp⟩

lemma is_topological_basis_standardBasis :
    @IsTopologicalBasis (Set α) _ standardBasis := by
  refine ⟨?_, ?_, ?_⟩
  · -- exists_subset_inter
    intro t₁ ht₁ t₂ ht₂ x hx
    simp only [standardBasis, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at ht₁ ht₂
    rcases ht₁ with ⟨p_ins₁, p_out₁, H_eq₁, H_disj₁⟩ | rfl
    · rcases ht₂ with ⟨p_ins₂, p_out₂, H_eq₂, H_disj₂⟩ | rfl
      · classical
        subst H_eq₁; subst H_eq₂
        obtain ⟨⟨hx_ins₁, hx_out₁⟩, hx_ins₂, hx_out₂⟩ := hx
        refine ⟨(p_ins₁ ∪ p_ins₂).inf principalOpen ∩ (p_out₁ ∪ p_out₂).inf coPrincipalOpen,
               ?_, ?_, ?_⟩
        · simp only [standardBasis, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
          left
          refine ⟨p_ins₁ ∪ p_ins₂, p_out₁ ∪ p_out₂, rfl, ?_⟩
          rw [Finset.disjoint_left]
          intro a ha_ins ha_out
          simp only [Finset.mem_union] at ha_ins ha_out
          rcases ha_ins with ha_ins₁ | ha_ins₂ <;> rcases ha_out with ha_out₁ | ha_out₂
          · exact Finset.disjoint_left.mp H_disj₁ ha_ins₁ ha_out₁
          · exact ins₁_out₂_disjoint ⟨hx_ins₁, hx_out₁⟩ ⟨hx_ins₂, hx_out₂⟩ H_disj₁ H_disj₂ ha_ins₁ ha_out₂
          · exact ins₁_out₂_disjoint ⟨hx_ins₂, hx_out₂⟩ ⟨hx_ins₁, hx_out₁⟩ H_disj₂ H_disj₁ ha_ins₂ ha_out₁
          · exact Finset.disjoint_left.mp H_disj₂ ha_ins₂ ha_out₂
        · simp only [Finset.inf_union, Set.mem_inter_iff]
          exact ⟨⟨hx_ins₁, hx_ins₂⟩, hx_out₁, hx_out₂⟩
        · intro y hy
          simp only [Finset.inf_union, Set.mem_inter_iff] at hy
          obtain ⟨⟨hy_ins₁, hy_ins₂⟩, hy_out₁, hy_out₂⟩ := hy
          exact ⟨⟨hy_ins₁, hy_out₁⟩, hy_ins₂, hy_out₂⟩
      · exact absurd hx.2 (by simp)
    · exact absurd hx.1 (by simp)
  · -- sUnion_eq
    ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨Set.univ, univ_mem_standardBasis, Set.mem_univ _⟩
  · -- eq_generateFrom
    apply le_antisymm
    · rw [le_generateFrom_iff_subset_isOpen]
      intro T hT
      simp only [standardBasis, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at hT
      rcases hT with ⟨p_ins, p_out, H_eq, H_disj⟩ | rfl
      · subst H_eq
        classical
        simp only [Set.mem_setOf_eq]
        apply IsOpen.inter
        · rw [← principalOpenFinset_eq_inter]
          exact (isClopen_principalOpenFinset p_ins).2
        · rw [← coPrincipalOpenFinset_eq_inter]
          exact (isClopen_coPrincipalOpenFinset p_out).2
      · simp only [Set.mem_setOf_eq]; exact isOpen_empty
    · rw [product_topology_generate_from]
      apply generateFrom_anti
      intro X hX
      simp only [Set.mem_iUnion] at hX
      obtain ⟨a, ha⟩ := hX
      simp only [opensOver, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      simp only [standardBasis, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
      rcases ha with rfl | rfl | rfl | rfl
      · left; exact ⟨{a}, ∅, by simp [Finset.inf_singleton], by simp⟩
      · left; exact ⟨∅, {a}, by simp [Finset.inf_singleton], by simp⟩
      · left; exact ⟨∅, ∅, by simp, by simp⟩
      · right; rfl

open Cardinal

lemma countable_chain_condition_set {α : Type u} :
    countable_chain_condition (Set α) := by
  apply countable_chain_condition_pi
  intro s hs
  apply countable_chain_condition_of_countable
  apply le_of_lt
  haveI : Fintype ↑s := hs.fintype
  rw [Cardinal.mk_arrow]
  apply Cardinal.power_lt_aleph0
  · rw [show (#Prop : Cardinal) = #Bool from Cardinal.mk_congr equiv_Prop_bool]
    simp
  · exact Cardinal.mk_lt_aleph0

end CantorSpace
end Mod_Flypitch4_CantorSpace

section Mod_Flypitch4_Collapse
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/collapse.lean — Part 1 (lines 1-450).
   Covers: top-level helpers (cardinal, ordinal, topological_space, propositional lemmas),
   PFun extension lemmas (inter/compatible/subfun/sup/pSup/singleton/extend_via/trivial_extension).
   Part 2 (lines 451-916) covers the collapse_poset structure and collapse_algebra.
   The `end Flypitch` at the bottom closes the namespace; Part 2 will reopen it.
-/


open Set TopologicalSpace Cardinal PSet

universe u v

namespace Flypitch

/-! ## Preliminary order lemmas (src lines 9-14) -/

/-! ## Cardinal helpers (src lines 28-50).
    Helper lemmas used in the collapse algebra section.
    In Lean 4 / Mathlib 4: `cardinal.sum` → `Cardinal.sum`, `cardinal.lift` → `Cardinal.lift`,
    `cardinal.sup` → `iSup`. -/

/-! ## Ordinal helpers (src lines 52-70) -/

/-! ## Topological space helpers (src lines 72-84) -/

/-! ## Propositional lemmas (src lines 100-131) -/

/-! ## PFun extensions (src lines 162-543)

    In Lean 4, `pfun` is `PFun` in Mathlib. Key mappings:
    - `pfun.dom` → `PFun.Dom`
    - `pfun.fn` → `PFun.fn`
    - `pfun.ran` → `PFun.ran`

    Many lemmas from the Lean 3 `pfun` namespace are not in Mathlib 4.
    We define them here using the `CPFun` prefix to avoid clashes,
    and avoid defining type class instances on `α →. β` directly. -/

namespace CPFun

attribute [local instance] Classical.propDecidable

variable {ι : Sort*} {α : Type*} {β : Type*}

/-! ### Domain / function basics (src 166-197) -/

/-- `Part.some (f.fn x h) = f x` -/
lemma some_fn {f : α →. β} {x : α} (h : x ∈ PFun.Dom f) :
    Part.some (PFun.fn f x h) = f x :=
  Part.some_get h

/-! ### Empty partial function (src 199-203) -/

/-! ### Subfun / le order on PFun (src 287-321) -/

/-! ### Compatible (src 324-345) -/

/-- Two functions are compatible if they agree on the intersection of their domains. -/
def compatible (f₁ f₂ : α →. β) : Prop :=
  ∀ (x : α), x ∈ PFun.Dom f₁ → x ∈ PFun.Dom f₂ → f₁ x = f₂ x

lemma compatible_comm {f₁ f₂ : α →. β} : compatible f₁ f₂ ↔ compatible f₂ f₁ := by
  simp only [compatible]
  constructor <;> (intro h x h1 h2; exact (h x h2 h1).symm)

/-! ### Intersection on PFun (src 278-284) -/

/-! ### Sup on PFun (src 351-400) -/

lemma mem_pfunSup {f₁ f₂ : α →. β} {x : α} {y : β} :
    y ∈ pfunSup f₁ f₂ x ↔ y ∈ f₁ x ∨ (y ∈ f₂ x ∧ x ∉ PFun.Dom f₁) := by
  by_cases hx : x ∈ PFun.Dom f₁
  · rw [pfunSup_eq_of_mem hx]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, hnx⟩)
      · exact h
      · exact absurd hx hnx
  · rw [pfunSup_eq_of_nmem hx]
    constructor
    · intro h; exact Or.inr ⟨h, hx⟩
    · rintro (h | ⟨h2, _⟩)
      · exact absurd (mem_Dom_of_mem h) hx
      · exact h2

lemma mem_pfunSup_of_compatible {f₁ f₂ : α →. β} {x : α} {y : β}
    (h : compatible f₁ f₂) :
    y ∈ pfunSup f₁ f₂ x ↔ y ∈ f₁ x ∨ y ∈ f₂ x := by
  rw [mem_pfunSup]
  constructor
  · rintro (h1 | ⟨h2, _⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl h1
    · by_cases hx : x ∈ PFun.Dom f₁
      · left
        have heq := h x hx (mem_Dom_of_mem h2)
        -- heq : f₁ x = f₂ x, so y ∈ f₁ x follows from y ∈ f₂ x and heq
        rw [heq]; exact h2
      · exact Or.inr ⟨h2, hx⟩

/-! ### Indexed Sup on PFun (src 405-450) -/

lemma pSup_helper {ι : Type*} {f : ι → α →. β} {x : α} :
    (∃ i, x ∈ PFun.Dom (f i)) ↔
    (∃ i, x ∈ PFun.Dom (f i) ∧ pSup f x = f i x) :=
  ⟨fun h => ⟨Classical.choose h, Classical.choose_spec h, dif_pos h⟩,
   fun ⟨i, h, _⟩ => ⟨i, h⟩⟩

lemma pSup_eq_of_mem {ι : Type*} {f : ι → α →. β} {x : α} {i : ι}
    (hf : ∀ i j, compatible (f i) (f j)) (h : x ∈ PFun.Dom (f i)) :
    pSup f x = f i x := by
  have hex : ∃ i, x ∈ PFun.Dom (f i) := ⟨i, h⟩
  obtain ⟨j, hj, h2j⟩ := pSup_helper.mp hex
  rw [h2j]; exact hf j i x hj h

/-- mem_pSup: port of pfun.mem_Sup (src lines 444-451). -/
lemma mem_pSup {ι : Type*} {f : ι → α →. β} {x : α} {y : β}
    (hf : ∀ i j, compatible (f i) (f j)) :
    y ∈ pSup f x ↔ ∃ i, y ∈ f i x := by
  constructor
  · intro hy
    have := mem_Dom_of_mem hy
    rw [dom_pSup, Set.mem_iUnion] at this
    rcases this with ⟨i, hi⟩
    exact ⟨i, by rwa [pSup_eq_of_mem hf hi] at hy⟩
  · rintro ⟨i, hi⟩
    rwa [pSup_eq_of_mem hf (mem_Dom_of_mem hi)]

/-! ### Additional Sup lemmas (src 453-470) -/

/-! ### singleton PFun (src 489-509) -/

/-! ### extend_via and trivial_extension (src 512-541) -/

/-- Extend `f` using `g` for all values where `f` is undefined.
    Port of pfun.extend_via (src line 512). -/
noncomputable def extend_via (f : α →. β) (g : α → β) : α → β :=
  fun x => if hx : x ∈ PFun.Dom f then PFun.fn f x hx else g x

lemma extend_via_pos {f : α →. β} {g : α → β} {x : α} (h : x ∈ PFun.Dom f) :
    extend_via f g x = PFun.fn f x h := by simp [h, extend_via]

lemma extend_via_neg {f : α →. β} {g : α → β} {x : α} (h : x ∉ PFun.Dom f) :
    extend_via f g x = g x := by simp [h, extend_via]

/-- Given a partial function f : X →. Y and a point y : Y, define an extension of f to X
    such that g(x) = y whenever x ∉ f.dom. Port of pfun.trivial_extension (src line 529). -/
noncomputable def trivial_extension (f : α →. β) (y : β) : α → β :=
  extend_via f (fun _ => y)

lemma trivial_extension_pos {f : α →. β} {y : β} {x : α} (h : x ∈ PFun.Dom f) :
    trivial_extension f y x = PFun.fn f x h :=
  extend_via_pos h

lemma trivial_extension_neg {f : α →. β} {y : β} {x : α} (h : x ∉ PFun.Dom f) :
    trivial_extension f y x = y :=
  extend_via_neg h

/-! ### pfunRan: the range of a partial function (src 472-484) -/

end CPFun

end Flypitch

/-! ## Section collapse_poset (src lines 545-766)
    Port of `section collapse_poset`. -/

namespace Flypitch

open CPFun Set TopologicalSpace Cardinal Flypitch.Regular

/-! ### CollapsePoset structure (src lines 547-621) -/

namespace CollapsePoset

variable {X Y : Type u} {κ : Cardinal.{u}}

/-- Union of two collapse posets (requires ℵ₀ ≤ κ).
    Port of collapse_poset.union (src line 566). -/
noncomputable def union (p₁ p₂ : CollapsePoset X Y κ) (h : ℵ₀ ≤ κ) : CollapsePoset X Y κ :=
  { f := CPFun.pfunSup p₁.f p₂.f,
    Hc := by
      rw [CPFun.dom_pfunSup]
      exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
        (Cardinal.add_lt_of_lt h p₁.Hc p₂.Hc) }

/-- The sup of a family of collapse posets (same universe, non-lifted).
    Port of collapse_poset.Sup (src line 613). -/
noncomputable def Sup {ι : Type u} (p : ι → CollapsePoset X Y κ)
    (h : #ι < κ.ord.cof) (hκ : ℵ₀ ≤ κ) : CollapsePoset X Y κ :=
  ⟨CPFun.pSup (fun i => (p i).f),
    by
      rw [CPFun.dom_pSup]
      apply lt_of_le_of_lt (Cardinal.mk_iUnion_le _)
      apply Cardinal.mul_lt_of_lt hκ
      · exact lt_of_lt_of_le h (Ordinal.cof_ord_le κ)
      · exact iSup_lt_of_lt_cof_ord h (fun i => (p i).Hc)⟩

end CollapsePoset

/-! ### collapse_space: the topology on X → Y (src lines 633-766) -/

section CollapseSpaceLemmas

variable {X Y : Type u}

lemma aleph0_le_aleph0_succ : ℵ₀ ≤ Order.succ (ℵ₀ : Cardinal) :=
  le_of_lt aleph0_lt_aleph0_succ

lemma zero_lt_aleph0_succ : 0 < Order.succ (ℵ₀ : Cardinal) :=
  lt_trans one_pos one_lt_aleph0_succ

lemma inter_principalOpen (hκ : ℵ₀ ≤ κ) {p₁ p₂ : CollapsePoset X Y κ}
    (H : CPFun.compatible p₁.f p₂.f) :
    CollapsePoset.principalOpen p₁ ∩ CollapsePoset.principalOpen p₂ =
    CollapsePoset.principalOpen (p₁.union p₂ hκ) := by
  ext f
  simp only [Set.mem_inter_iff, CollapsePoset.mem_principalOpen_iff,
             CollapsePoset.union, CPFun.mem_pfunSup_of_compatible H]
  constructor
  · intro ⟨h1, h2⟩ x y hy
    rcases hy with h | h
    · exact h1 x y h
    · exact h2 x y h
  · intro h
    constructor
    · intro x y hy; exact h x y (Or.inl hy)
    · intro x y hy; exact h x y (Or.inr hy)

/-- The basis for the collapse space. Port of collapse_space_basis (src line 704). -/
def collapseSpaceBasis (X Y : Type u) : Set (Set (X → Y)) :=
  insert (∅ : Set (X → Y))
    (Set.image CollapsePoset.principalOpen
      (Set.univ : Set (CollapsePoset X Y (Order.succ ℵ₀))))

/-- The basis is indeed a topological basis. Port of collapse_space_basis_spec (src line 709). -/
local instance : TopologicalSpace (X → Y) := collapseSpace X Y
lemma collapseSpaceBasis_spec : IsTopologicalBasis (collapseSpaceBasis X Y) := by
  apply IsTopologicalBasis.mk
  · -- Condition 1: For every pair P, P' in the basis and f ∈ P ∩ P', find P'' ∈ basis with f ∈ P'' ⊆ P ∩ P'
    intro P HP P' HP' f H_mem_inter
    rw [collapseSpaceBasis] at HP HP'
    rcases HP with rfl | ⟨p, _, rfl⟩ <;> rcases HP' with rfl | ⟨p', _, rfl⟩
    · exact absurd H_mem_inter.1 (Set.notMem_empty _)
    · exact absurd H_mem_inter.1 (Set.notMem_empty _)
    · exact absurd H_mem_inter.2 (Set.notMem_empty _)
    · -- Both are principal opens
      have hle : ℵ₀ ≤ Order.succ (ℵ₀ : Cardinal) := aleph0_le_aleph0_succ
      by_cases H_compat : CPFun.compatible p.f p'.f
      · -- Use the union poset
        refine ⟨CollapsePoset.principalOpen (p.union p' hle),
               Set.mem_insert_of_mem _ ⟨p.union p' hle, trivial, rfl⟩,
               ?_, ?_⟩
        · rw [inter_principalOpen hle H_compat] at H_mem_inter; exact H_mem_inter
        · rw [← inter_principalOpen hle H_compat]
      · -- Incompatible: intersection is empty, contradiction
        exfalso
        rcases H_mem_inter with ⟨H₁, H₂⟩
        rw [CollapsePoset.mem_principalOpen_iff] at H₁ H₂
        rw [CPFun.compatible] at H_compat
        push Not at H_compat
        rcases H_compat with ⟨x, hx₁, hx₂, hneq⟩
        apply hneq
        have e1 := H₁ x (PFun.fn p.f x hx₁) (CPFun.fn_mem hx₁)
        have e2 := H₂ x (PFun.fn p'.f x hx₂) (CPFun.fn_mem hx₂)
        -- e1 : f x = PFun.fn p.f x hx₁
        -- e2 : f x = PFun.fn p'.f x hx₂
        -- need : p.f x = p'.f x
        rw [← CPFun.some_fn hx₁, ← CPFun.some_fn hx₂, ← e1, e2]
  · -- Condition 2: sUnion of basis = univ
    simp only [Set.sUnion_eq_univ_iff, collapseSpaceBasis]
    intro f
    exact ⟨CollapsePoset.principalOpen (CollapsePoset.empty zero_lt_aleph0_succ),
           Set.mem_insert_of_mem _ ⟨_, trivial, rfl⟩,
           by simp [CollapsePoset.principalOpen_empty]⟩
  · -- Condition 3: generateFrom (collapseSpaceBasis) = collapseSpaceInst
    simp only [collapseSpaceBasis, collapseSpace]
    apply _root_.le_antisymm
    · rw [le_generateFrom_iff_subset_isOpen]
      intro T HT
      simp only [Set.mem_insert_iff] at HT
      rcases HT with rfl | HT
      · exact @isOpen_empty _ (generateFrom _)
      · exact isOpen_generateFrom_of_mem HT
    · exact generateFrom_anti (Set.subset_insert _ _)

lemma trivialExtension_mem_principalOpen {p : CollapsePoset X Y κ} {y : Y} :
    CPFun.trivial_extension p.f y ∈ CollapsePoset.principalOpen p := by
  rw [CollapsePoset.mem_principalOpen_iff]
  intro x z hz
  rw [CPFun.trivial_extension_pos (CPFun.mem_Dom_of_mem hz)]
  exact CPFun.fn_eq_of_mem hz _

end CollapseSpaceLemmas

/-! ## Section omega_closed_dense_subset (src lines 768-797) -/

section OmegaClosedDense

variable {α : Type*} [NontrivialCompleteBooleanAlgebra α]

/-- Any ω-indexed downward chain in D has an intersection in D.
    Port of omega_closed (src line 773). -/
def OmegaClosed (D : Set α) : Prop :=
  ∀ (s : ℕ → α), (∀ n, s n ∈ D) → (∀ n, ⊥ < s n) → (∀ n, s (n + 1) ≤ s n) → (⨅ n, s n) ∈ D

/-- Dense subset: ⊥ ∉ D and every nonzero element has something in D below it.
    Port of dense_subset (src line 776). -/
def DenseSubset (D : Set α) : Prop :=
  ⊥ ∉ D ∧ ∀ x, ⊥ < x → ∃ y ∈ D, y ≤ x

/-- Port of dense_omega_closed_subset (src line 779). -/
def DenseOmegaClosed (D : Set α) : Prop :=
  DenseSubset D ∧ OmegaClosed D

lemma nonzero_of_mem_DenseOmegaClosed {x : α} {D : Set α}
    (H : DenseOmegaClosed D) (H_mem : x ∈ D) : ⊥ < x := by
  rcases H.1 with ⟨hbot, _⟩
  rcases lt_or_eq_of_le (bot_le (a := x)) with h | h
  · exact h
  · exact absurd (h ▸ H_mem) hbot

lemma nonzero_iInf_of_mem_DenseOmegaClosed {s : ℕ → α} {D : Set α}
    (H : DenseOmegaClosed D) (H_chain : ∀ n, s (n + 1) ≤ s n)
    (H_mem : ∀ n, s n ∈ D) : ⊥ < ⨅ n, s n := by
  apply nonzero_of_mem_DenseOmegaClosed H
  exact H.2 s H_mem (fun n => nonzero_of_mem_DenseOmegaClosed H (H_mem n)) H_chain

end OmegaClosedDense

/-! ## Section collapse_algebra (src lines 800-812) -/

variable {X Y : Type u}

/-! ## Section collapse_poset_dense (src lines 814-906) -/

section CollapsePosetDense

local instance collapseSpaceInst' : TopologicalSpace (X → Y) := collapseSpace X Y

local notation "ι" => collapseInclusion

lemma collapsePoset_dense_basis :
    ∀ T ∈ collapseSpaceBasis X Y, ∀ _h_nonempty : T ≠ ∅,
      ∃ p : CollapsePoset X Y (Order.succ ℵ₀), (ι p).val ⊆ T := by
  intro T H_mem_basis h_ne
  rcases H_mem_basis with rfl | ⟨p, _, rfl⟩
  · exact absurd rfl h_ne
  · exact ⟨p, le_refl _⟩

lemma collapsePoset_dense [Nonempty (X → Y)] {b : CollapseAlgebra X Y}
    (H : ⊥ < b) : ∃ p : CollapsePoset X Y (Order.succ ℵ₀), ι p ≤ b := by
  have hne : b.val.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    apply ne_of_gt H
    apply RegularOpens.ext
    rw [h, ← RegularOpens.bot_val]; rfl
  rcases hne with ⟨f, hf⟩
  have hopen : IsOpen b.val := isOpen_of_isRegularOpen b.property
  rcases collapseSpaceBasis_spec.exists_subset_of_mem_open hf hopen with ⟨v, hv₁, hv₂, hv₃⟩
  have hv_ne : v ≠ ∅ := fun h => absurd (h ▸ hv₂) (Set.notMem_empty _)
  rcases collapsePoset_dense_basis v hv₁ hv_ne with ⟨p, hp⟩
  exact ⟨p, hp.trans hv₃⟩

/-- Port of compatible_of_inclusion_le_inclusion (src line 845). -/
lemma compatible_of_inclusion_le [Nonempty (X → Y)]
    {p q : CollapsePoset X Y (Order.succ ℵ₀)} (h : ι p ≤ ι q) : CPFun.compatible p.f q.f := by
  simp only [collapseInclusion, RegularOpens.le_iff_subset] at h
  intro x px qx
  have key : CPFun.trivial_extension p.f (PFun.fn p.f x px) ∈ CollapsePoset.principalOpen q :=
    h trivialExtension_mem_principalOpen
  rw [CollapsePoset.mem_principalOpen_iff] at key
  have hfx := key x (PFun.fn q.f x qx) (CPFun.fn_mem qx)
  rw [CPFun.trivial_extension_pos px] at hfx
  -- hfx : PFun.fn p.f x px = PFun.fn q.f x qx
  -- goal: p.f x = q.f x
  rw [← CPFun.some_fn px, ← CPFun.some_fn qx]
  congr 1

lemma principal_open_eq_iInf_of_eq_inter [Nonempty (X → Y)] {I : Type*}
    {s : I → CollapseAlgebra X Y} {s_infty : CollapseAlgebra X Y}
    (H_eq_inter : s_infty.val = ⋂ n, (s n).val) : s_infty = ⨅ n, s n := by
  apply @RegularOpens.ext _ (collapseSpace X Y)
  rw [show (⨅ n, s n : CollapseAlgebra X Y).val = (⋂ i, (s i).val)ᵖᵖ from
      @RegularOpens.fst_iInf _ (collapseSpace X Y) I s]
  rw [← H_eq_inter]
  exact (@Flypitch.Regular.isRegularOpen_eq_p_p _ (collapseSpace X Y) _ s_infty.property).symm

/-- Principal opens form a dense ω-closed subset of the collapse algebra.
    Port of principal_opens_dense_omega_closed (src line 867). -/
lemma principalOpens_denseOmegaClosed [Nonempty (X → Y)] :
    DenseOmegaClosed (Set.range ι : Set (CollapseAlgebra X Y)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- ⊥ ∉ range ι: principalOpen p ≠ ∅ because trivial_extension witnesses it
    rintro ⟨p, hp⟩
    have hval : (collapseInclusion p).val = (⊥ : CollapseAlgebra X Y).val := congr_arg _ hp
    simp only [collapseInclusion, Subtype.coe_mk] at hval
    have hbot : (⊥ : CollapseAlgebra X Y).val = ∅ := RegularOpens.bot_val
    rw [hbot] at hval
    obtain ⟨g⟩ := ‹Nonempty (X → Y)›
    have hmem : CPFun.extend_via p.f g ∈ CollapsePoset.principalOpen p := by
      rw [CollapsePoset.mem_principalOpen_iff]
      intro x y hy
      have hx : x ∈ PFun.Dom p.f := hy.fst
      rw [CPFun.extend_via_pos hx]
      exact Part.mem_unique (Part.get_mem hx) hy
    rw [hval] at hmem
    exact Set.notMem_empty _ hmem
  · -- Dense: every nonzero element has something in range ι below it
    intro o ho
    have h2o : o.val ≠ ∅ := by
      intro h; apply ne_of_gt ho
      apply RegularOpens.ext
      rw [h, ← RegularOpens.bot_val]; rfl
    have hopen : IsOpen o.val := isOpen_of_isRegularOpen o.property
    have hone : o.val.Nonempty := Set.nonempty_iff_ne_empty.mpr h2o
    rcases hone with ⟨f, hf⟩
    rcases collapseSpaceBasis_spec.exists_subset_of_mem_open hf hopen with ⟨u, hu, h2u, h3u⟩
    have hu_ne : u ≠ ∅ := fun h => absurd (h ▸ h2u) (Set.notMem_empty _)
    rcases collapsePoset_dense_basis u hu hu_ne with ⟨p, hp⟩
    exact ⟨ι p, Set.mem_range_self p, hp.trans h3u⟩
  · -- OmegaClosed: ω-indexed downward chain (src/collapse.lean:882-905)
    -- We build P := CollapsePoset.Sup of the chain (using ULift.{u} ℕ since the
    -- index type must live in `Type u`), then show principalOpen P equals the
    -- intersection ⋂ n, principalOpen (g n), so ι P is the infimum.
    intro f hf hpos h3f
    choose g hg using hf
    simp only [(hg _).symm] at h3f ⊢
    clear hg hpos f
    -- Descending chain on the inclusions
    have hdesc : ∀ ⦃i j : ℕ⦄, i ≤ j → ι (g j) ≤ ι (g i) := by
      intro i j hij
      induction hij with
      | refl => exact le_refl _
      | step _ ih => exact (h3f _).trans ih
    -- Pairwise compatibility of the underlying CPFuns
    have hcompat : ∀ (i j : ℕ), CPFun.compatible (g i).f (g j).f := by
      intro i j
      rcases le_total i j with h | h
      · rw [CPFun.compatible_comm]
        exact compatible_of_inclusion_le (hdesc h)
      · exact compatible_of_inclusion_le (hdesc h)
    -- Lift the index to Type u, then form Sup
    let g' : ULift.{u} ℕ → CollapsePoset X Y (Order.succ ℵ₀) := fun n => g n.down
    have hreg : Cardinal.IsRegular (Order.succ (ℵ₀ : Cardinal.{u})) :=
      Cardinal.isRegular_succ le_rfl
    have h_cof : #(ULift.{u} ℕ) < (Order.succ (ℵ₀ : Cardinal.{u})).ord.cof := by
      rw [hreg.cof_ord, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact aleph0_lt_aleph0_succ
    let P : CollapsePoset X Y (Order.succ ℵ₀) :=
      CollapsePoset.Sup g' h_cof aleph0_le_aleph0_succ
    have hcompat' : ∀ (i j : ULift.{u} ℕ), CPFun.compatible (g' i).f (g' j).f :=
      fun i j => hcompat i.down j.down
    refine ⟨P, ?_⟩
    -- Show ι P = ⨅ n, ι (g n) by establishing the inter equality on .val
    apply principal_open_eq_iInf_of_eq_inter
    -- Goal: (ι P).val = ⋂ n, (ι (g n)).val
    show CollapsePoset.principalOpen P = ⋂ n, CollapsePoset.principalOpen (g n)
    ext h
    simp only [Set.mem_iInter, CollapsePoset.mem_principalOpen_iff]
    constructor
    · -- h ∈ principalOpen P → ∀ k, h ∈ principalOpen (g k)
      intro H k x y Hy
      apply H x y
      -- y ∈ P.f x ↔ ∃ i, y ∈ (g' i).f x; supply i = ⟨k⟩
      change y ∈ CPFun.pSup (fun i : ULift.{u} ℕ => (g' i).f) x
      rw [CPFun.mem_pSup hcompat']
      exact ⟨ULift.up k, Hy⟩
    · -- (∀ k, h ∈ principalOpen (g k)) → h ∈ principalOpen P
      intro H x y Hy
      change y ∈ CPFun.pSup (fun i : ULift.{u} ℕ => (g' i).f) x at Hy
      rw [CPFun.mem_pSup hcompat'] at Hy
      obtain ⟨i, hi⟩ := Hy
      exact H i.down x y hi

end CollapsePosetDense

/-! ## Final: collapse_boolean_algebra (src lines 910-916) -/

end Flypitch
end Mod_Flypitch4_Collapse


