-- Prove2me | Definitions.hex_90.hex_79.Def_definable_saturated_flypitch_05
-- name    : definable_saturated_flypitch_05
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:50:28.019172+00:00
-- url     : https://prove2.me/theorems/9079ce66-26cb-59f0-8e67-9d12910384e4
-- title:
--   Definable saturated arithmetic: Flypitch4 Boolean-valued forcing supplement (05)
-- statement:
--   Supplementary Boolean-valued set theory and forcing lemmas from `Flypitch4` (not already present in `Def_CH_Cohen_Library01`–`10`) required for the relative consistency of CH with a parameter-free definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   This bundle extends `Def_CH_Cohen_Library10` with declarations from: Flypitch4.RegularOpenAlgebra.
--
--   **Formalization Note.** Ported under Apache-2.0 from Jesse Han and Floris van Doorn's Flypitch, Ian Klatzco's Lean 4 port, and Elliot Glazer's `erdos501` (`218d1c1e46f77d4db80e566d1721782e85b94a17`).
-- source:
--   https://github.com/elliotglazer/erdos501/tree/218d1c1e46f77d4db80e566d1721782e85b94a17/Flypitch4

import Definitions.hex_57.hex_c8.Def_CH_Cohen_Library10
import Definitions.hex_52.hex_24.Def_definable_saturated_flypitch_04
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Flypitch4_RegularOpenAlgebra
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/regular_open_algebra.lean (complete, lines 1-722).

Namespace: everything lives in `Flypitch` namespace to avoid clashing with mathlib's `IsRegular`.
The `ᵖ` postfix for `perp` is declared globally after the namespace.
-/


open Set TopologicalSpace

universe u

namespace Flypitch

/-! ## topology_lemmas section -/

section topology_lemmas

variable {α : Type u} [TopologicalSpace α]

/-- A set S is dense: it meets every nonempty open set. -/
def Dense' (S : Set α) : Prop :=
  ∀ U : Set α, IsOpen U → U.Nonempty → (U ∩ S).Nonempty

/-- S is relatively dense in S₀: every open set meeting S₀ also meets S₀ ∩ S. -/
def RelDense (S₀ S : Set α) : Prop :=
  ∀ U : Set α, IsOpen U → (U ∩ S₀).Nonempty → (U ∩ S₀ ∩ S).Nonempty

/-- Dense' S corresponds to mathlib's Dense. -/
lemma dense'_iff_mathlib {S : Set α} : Dense' S ↔ Dense S :=
  dense_iff_inter_open.symm

lemma closure_univ_of_dense {S : Set α} (H_dense : Dense' S) : closure S = Set.univ :=
  (dense'_iff_mathlib.mp H_dense).closure_eq

lemma closure_rel_dense_of_open {S₀ S : Set α} (H_open : IsOpen S₀)
    (H_rel_dense : RelDense S₀ S) : closure S ∩ S₀ = S₀ := by
  ext x; constructor
  · exact fun ⟨_, H₂⟩ => H₂
  · intro H_mem
    refine ⟨?_, H_mem⟩
    rw [mem_closure_iff]
    intro o Ho hxo
    have h_ne : (o ∩ S₀).Nonempty := ⟨x, hxo, H_mem⟩
    rcases H_rel_dense o Ho h_ne with ⟨y, ⟨⟨hy_o, _⟩, hy_S⟩⟩
    exact ⟨y, hy_o, hy_S⟩

/-- S is relatively dense in S₀ with respect to basis 𝓑. -/
def RelDenseInBasis (S₀ : Set α) (S : Set α) {𝓑 : Set (Set α)}
    (_H_basis : IsTopologicalBasis 𝓑) : Prop :=
  ∀ B ∈ 𝓑, (B ∩ S₀).Nonempty → (B ∩ S₀ ∩ S).Nonempty

lemma rel_dense_of_dense_in_basis (S₀ : Set α) (S : Set α) {𝓑 : Set (Set α)}
    (H_basis : IsTopologicalBasis 𝓑) (H : RelDenseInBasis S₀ S H_basis) : RelDense S₀ S := by
  intro U HU ⟨a, ha_U, ha_S₀⟩
  rcases H_basis.exists_subset_of_mem_open ha_U HU with ⟨B, HB₁, HB₂, HB₃⟩
  rcases H B HB₁ ⟨a, HB₂, ha_S₀⟩ with ⟨x, ⟨hxB, hxS₀⟩, hxS⟩
  exact ⟨x, ⟨HB₃ hxB, hxS₀⟩, hxS⟩

end topology_lemmas

/-! ## regular section -/

section regular

variable {α : Type u} [TopologicalSpace α]

end regular

end Flypitch

-- Declare ᵖ postfix globally (outside namespace)

/-! ## Lemmas about perp and IsRegularOpen in namespace Flypitch.Regular -/

namespace Flypitch.Regular

open Flypitch

variable {α : Type u} [TopologicalSpace α]

end Flypitch.Regular

/-! ## regular_algebra section

Port of: `section regular_algebra` (src/regular_open_algebra.lean lines 349-722).
Builds the complete Boolean algebra structure on regular open sets.
-/

namespace Flypitch

open Flypitch.Regular

/-! ### The type of regular open sets -/

namespace RegularOpens

variable {α : Type u} [TopologicalSpace α]

@[ext] theorem ext {x y : RegularOpens α} (h : (x : Set α) = y) : x = y := Subtype.ext h

-- Helper: extract val image of a set of regular opens
-- (using Set.image (·.val) avoids the ↑𝒮 coercion issue in where blocks)

/-! ### Key set lemmas -/

/-! ### Order on RegularOpens (needed before instance) -/

/-! ### Auxiliary lemmas for the CBA instance -/

-- Auxiliary: sSup upper bound for a ∈ s


-- Auxiliary: sSup is least upper bound


-- Auxiliary: sInf lower bound for a ∈ s


-- Auxiliary: a ≤ sInf s when a ≤ all b ∈ s


/-! ### Complete Boolean Algebra instance

Build everything in one `where` block to avoid coherence issues.
-/

/-! ### Convenience simp lemmas (work once the instance is defined) -/

lemma le_iff_subset {S₁ S₂ : RegularOpens α} : S₁ ≤ S₂ ↔ (S₁ : Set α) ⊆ S₂ := Iff.rfl

/-! ### NontrivialCompleteBooleanAlgebra -/

/-! ### Density lemmas -/

open Flypitch.Regular in
/-- If S is dense, Sᵖᵖ = univ. Port of src:649. -/
lemma p_p_eq_univ_of_dense {S : Set α} (H_dense : Dense' S) : Sᵖᵖ = Set.univ := by
  simp only [perp_unfold, closure_univ_of_dense H_dense,
    Set.compl_univ, closure_empty, Set.compl_empty]

open Flypitch.Regular in
/-- If S is rel-dense in open S₀, then S₀ ∩ Sᵖᵖ = S₀. Port of src:653. -/
lemma p_p_eq_univ_of_rel_dense_of_open {S₀ S : Set α} (H_open : IsOpen S₀)
    (H_rel_dense : RelDense S₀ S) : S₀ ∩ Sᵖᵖ = S₀ := by
  rw [p_p_eq_int_cl]
  have hcl : closure S ∩ S₀ = S₀ := closure_rel_dense_of_open H_open H_rel_dense
  -- hcl: closure S ∩ S₀ = S₀, so S₀ ⊆ closure S
  have hS₀_sub_cl : S₀ ⊆ closure S := by
    intro x hx
    have : x ∈ closure S ∩ S₀ := by rw [hcl]; exact hx
    exact this.1
  exact Set.inter_eq_left.mpr (H_open.subset_interior_iff.mpr hS₀_sub_cl)

/-- If the union of rO is dense, then ⨆ rO = ⊤. Port of src:659. -/
lemma sSup_eq_top_of_dense_Union {ι : Type u} {rO : ι → RegularOpens α}
    (H_dense : Dense' (⋃₀ (Set.image (·.val) (Set.range rO)))) :
    (⨆ i, rO i : RegularOpens α) = ⊤ := by
  apply ext; rw [top_val]
  show (sSup (Set.range rO)).val = Set.univ
  rw [sSup_val, p_p_eq_univ_of_dense H_dense]

/-! ### CCC for regular opens -/

/-- If α satisfies the CCC, so do its regular opens. Port of src:674. -/
lemma CCC_regular_opens (h : countable_chain_condition α) : CCC (RegularOpens α) := by
  intro ι O hO h2O
  -- Step 1: O is injective on ι
  have O_inj : Function.Injective O := by
    intro x y hxy
    by_contra hne
    have hle := h2O x y hne
    rw [hxy, inf_idem] at hle
    exact (Std.not_le_of_gt (hO y)) hle
  -- Step 2: The composition Subtype.val ∘ O is also injective
  have hValInj : Function.Injective (Subtype.val ∘ O) :=
    Subtype.val_injective.comp O_inj
  -- Step 3: The range consists of open sets
  have hopen : ∀ ⦃o : Set α⦄, o ∈ Set.range (Subtype.val ∘ O) → IsOpen o := by
    rintro _ ⟨x, rfl⟩
    exact isOpen_of_isRegularOpen (O x).property
  -- Step 4: The range is pairwise disjoint
  have hpwd : (Set.range (Subtype.val ∘ O)).PairwiseDisjoint id := by
    intro a ha b hb hab
    rcases ha with ⟨x, rfl⟩
    rcases hb with ⟨y, rfl⟩
    have hne : x ≠ y := fun heq => hab (congr_arg (Subtype.val ∘ O) heq)
    have hle := h2O x y hne
    simp only [Function.onFun, id, Set.disjoint_left]
    intro z hz1 hz2
    have : z ∈ (O x ⊓ O y).val := by rw [inf_val]; exact ⟨hz1, hz2⟩
    have hbot : (O x ⊓ O y).val ⊆ (⊥ : RegularOpens α).val := hle
    exact absurd (hbot this) (by simp [bot_val])
  -- Step 5: Apply CCC for α and convert cardinal bound
  have hcnt := h _ hopen hpwd
  calc Cardinal.mk ι = Cardinal.mk (Set.range (Subtype.val ∘ O)) := (Cardinal.mk_range_eq _ hValInj).symm
    _ ≤ Cardinal.aleph0 := hcnt.le_aleph0

/-! ### bot_lt and fst lemmas -/

/-- ⊥ < o iff o is nonempty. Port of src:691. -/
lemma bot_lt_iff [Nonempty α] {o : RegularOpens α} : ⊥ < o ↔ ∃ x, x ∈ (o : Set α) := by
  constructor
  · intro h
    have hne : (o : Set α) ≠ ∅ := by
      intro heq
      have : (⊥ : RegularOpens α) = o := by apply ext; rw [bot_val, heq]
      exact absurd this (ne_of_lt h)
    exact Set.nonempty_iff_ne_empty.mpr hne
  · rintro ⟨x, hx⟩
    exact lt_of_le_of_ne bot_le (fun h => by simp [← h, bot_val] at hx)

/-- ↑(⨆ i, f i) = (⋃ i, (f i).val)ᵖᵖ. Port of src:699. -/
lemma fst_iSup {ι : Type*} {f : ι → RegularOpens α} :
    (⨆ i, f i : RegularOpens α).val = (⋃ i, (f i).val)ᵖᵖ := by
  show (sSup (Set.range f)).val = _
  rw [fst_sSup]
  congr 1
  ext x
  simp [Set.mem_iUnion, Set.mem_sUnion, Set.mem_image, Set.mem_range]

/-- ↑(⨅ i, f i) = (⋂ i, (f i).val)ᵖᵖ. Port of src:713. -/
lemma fst_iInf {ι : Type*} {f : ι → RegularOpens α} :
    (⨅ i, f i : RegularOpens α).val = (⋂ i, (f i).val)ᵖᵖ := by
  show (sInf (Set.range f)).val = _
  rw [fst_sInf]
  congr 1
  ext x
  simp [Set.mem_iInter, Set.mem_sInter, Set.mem_image, Set.mem_range]

end RegularOpens

end Flypitch
end Mod_Flypitch4_RegularOpenAlgebra


