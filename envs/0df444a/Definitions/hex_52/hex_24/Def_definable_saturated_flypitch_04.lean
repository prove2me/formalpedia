-- Prove2me | Definitions.hex_52.hex_24.Def_definable_saturated_flypitch_04
-- name    : definable_saturated_flypitch_04
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:49:55.20325+00:00
-- url     : https://prove2.me/theorems/5224de84-8ba6-46ec-9124-e2ca5f0a8457
-- title:
--   Definable saturated arithmetic: Flypitch4 Boolean-valued forcing supplement (04)
-- statement:
--   Supplementary Boolean-valued set theory and forcing lemmas from `Flypitch4` (not already present in `Def_CH_Cohen_Library01`–`10`) required for the relative consistency of CH with a parameter-free definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   This bundle extends `Def_CH_Cohen_Library10` with declarations from: Flypitch4.Bvm.
--
--   **Formalization Note.** Ported under Apache-2.0 from Jesse Han and Floris van Doorn's Flypitch, Ian Klatzco's Lean 4 port, and Elliot Glazer's `erdos501` (`218d1c1e46f77d4db80e566d1721782e85b94a17`).
-- source:
--   https://github.com/elliotglazer/erdos501/tree/218d1c1e46f77d4db80e566d1721782e85b94a17/Flypitch4

import Definitions.hex_57.hex_c8.Def_CH_Cohen_Library10
import Definitions.hex_c2.hex_49.Def_definable_saturated_flypitch_03
import Mathlib.Data.Set.Countable
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Topology.Bases
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Flypitch4_Bvm
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/bvm.lean lines 1-700 — Task 10a -/


open scoped Flypitch

/-! ## Namespace Lattice — natural deduction lemmas in BA -/

namespace Lattice

section natded
variable {𝔹 : Type*} [CompleteBooleanAlgebra 𝔹]

-- src/bvm.lean:21


-- src/bvm.lean:25


-- src/bvm.lean:29


-- src/bvm.lean:33


-- src/bvm.lean:37
lemma bv_or_elim {b₁ b₂ c : 𝔹} (h : b₁ ≤ c) (h' : b₂ ≤ c) : b₁ ⊔ b₂ ≤ c :=
  sup_le h h'

-- src/bvm.lean:40


-- src/bvm.lean:43


-- src/bvm.lean:46
lemma bv_exfalso {a b : 𝔹} (h : a ≤ ⊥) : a ≤ b :=
  le_trans h bot_le

-- src/bvm.lean:49


-- src/bvm.lean:53


-- src/bvm.lean:57


-- src/bvm.lean:61


-- src/bvm.lean:68


-- src/bvm.lean:72


-- src/bvm.lean:78


-- src/bvm.lean:82


-- src/bvm.lean:88


-- src/bvm.lean:91


-- src/bvm.lean:94


-- src/bvm.lean:97
lemma bv_imp_iff {Γ b₁ b₂ : 𝔹} :
    Γ ≤ b₁ ⟹ b₂ ↔ (∀ {Γ' : 𝔹}, Γ' ≤ Γ → Γ' ≤ b₁ → Γ' ≤ b₂) := by
  constructor
  · intro H Γ' H_le H'
    rw [← deduction] at H
    exact le_trans (le_inf H_le H') H
  · intro H
    rw [← deduction]; exact H inf_le_left inf_le_right

-- src/bvm.lean:107
lemma bv_biimp_iff {b₁ b₂ : 𝔹} {Γ : 𝔹} :
    (Γ ≤ (b₁ ⇔ b₂)) ↔ (∀ {Γ' : 𝔹}, Γ' ≤ Γ → (Γ' ≤ b₁ ↔ Γ' ≤ b₂)) := by
  constructor
  · intro H
    have Hmp : Γ ≤ b₁ ⟹ b₂ := le_trans H inf_le_left
    have Hmpr : Γ ≤ b₂ ⟹ b₁ := le_trans H inf_le_right
    intro Γ' H_le
    exact ⟨bv_imp_iff.mp Hmp H_le, bv_imp_iff.mp Hmpr H_le⟩
  · intro H
    apply le_inf
    · rw [bv_imp_iff]; exact fun H_le H' => (H H_le).mp H'
    · rw [bv_imp_iff]; exact fun H_le H' => (H H_le).mpr H'

-- src/bvm.lean:122


-- src/bvm.lean:124
lemma bv_or_left {a b₁ b₂ : 𝔹} (h₁ : a ≤ b₁) : a ≤ b₁ ⊔ b₂ :=
  le_trans h₁ le_sup_left

-- src/bvm.lean:126
lemma bv_or_right {a b₁ b₂ : 𝔹} (h₂ : a ≤ b₂) : a ≤ b₁ ⊔ b₂ :=
  le_trans h₂ le_sup_right

-- src/bvm.lean:128 (bv_and.left → bv_and_left)
lemma bv_and_left {a b : 𝔹} {Γ : 𝔹} (H : Γ ≤ a ⊓ b) : Γ ≤ a :=
  le_trans H inf_le_left

-- src/bvm.lean:131 (bv_and.right → bv_and_right)


-- src/bvm.lean:134


-- src/bvm.lean:137
lemma bv_imp_intro_lemma {a b c : 𝔹} (h : a ⊓ b ≤ c) : a ≤ b ⟹ c := by
  rwa [deduction] at h

-- src/bvm.lean:140


-- src/bvm.lean:143


-- src/bvm.lean:146


-- src/bvm.lean:149
lemma bv_context_apply {β : Type*} [CompleteBooleanAlgebra β] {Γ a₁ a₂ : β}
    (h₁ : Γ ≤ a₁ ⟹ a₂) (h₂ : Γ ≤ a₁) : Γ ≤ a₂ :=
  context_imp_elim h₁ h₂

-- src/bvm.lean:152


-- src/bvm.lean:155


end natded
end Lattice

open Lattice

universe u

/-! ## pSet namespace — small additions -/

namespace PSet

-- src/bvm.lean:173-184


end PSet

/-! ## bSet — boolean-valued model of ZFC -/

-- τ is a B-name if and only if τ is a set of pairs of the form ⟨σ, b⟩, where σ is
-- a B-name and b ∈ B.


namespace bSet

open scoped Flypitch

variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]

-- src/bvm.lean:203


-- src/bvm.lean:206


-- src/bvm.lean:208


-- src/bvm.lean:211


-- src/bvm.lean:215


-- src/bvm.lean:218


-- src/bvm.lean:221

-- src/bvm.lean:229


-- src/bvm.lean:232


-- src/bvm.lean:238

def bv_eq' (Γ : 𝔹) : bSet 𝔹 → bSet 𝔹 → Prop := fun x y => Γ ≤ x =ᴮ y

-- src/bvm.lean:255

-- src/bvm.lean:269


-- src/bvm.lean:278


-- src/bvm.lean:281

-- src/bvm.lean:286


-- src/bvm.lean:295


-- src/bvm.lean:298


-- src/bvm.lean:302


-- src/bvm.lean:305

-- src/bvm.lean:310


-- src/bvm.lean:313


-- src/bvm.lean:316


-- src/bvm.lean:319


-- src/bvm.lean:322


-- src/bvm.lean:328


-- src/bvm.lean:331


-- src/bvm.lean:334


-- src/bvm.lean:338


-- src/bvm.lean:341


-- src/bvm.lean:354

-- src/bvm.lean:361


-- src/bvm.lean:366
theorem bSet_axiom_of_extensionality (x y : bSet 𝔹) :
    (⨅ (z : bSet 𝔹), (z ∈ᴮ x ⟹ z ∈ᴮ y) ⊓ (z ∈ᴮ y ⟹ z ∈ᴮ x)) ≤ x =ᴮ y := by
  rw [bv_eq_unfold]
  apply le_inf <;> apply le_iInf <;> intro i
  · apply iInf_le_of_le (x.func i)
    apply inf_le_left.trans
    apply imp_le_of_left_le
    cases x with | mk xα xA xB =>
    simp only [func, bval, mem]
    exact le_iSup_of_le i (le_inf le_rfl (by simp))
  · apply iInf_le_of_le (y.func i)
    apply inf_le_right.trans
    apply imp_le_of_left_le
    cases y with | mk yα yA yB =>
    simp only [func, bval, mem]
    exact le_iSup_of_le i (le_inf le_rfl (by simp))

-- src/bvm.lean:381


-- src/bvm.lean:387


-- src/bvm.lean:393


-- src/bvm.lean:396
lemma subset_subset_of_eq' {x y : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ x =ᴮ y) :
    Γ ≤ x ⊆ᴮ y ∧ Γ ≤ y ⊆ᴮ x := by
  rw [eq_iff_subset_subset] at H
  exact ⟨le_trans H inf_le_left, le_trans H inf_le_right⟩

-- src/bvm.lean:399
lemma subset_of_eq {x y : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ x =ᴮ y) : Γ ≤ x ⊆ᴮ y :=
  (subset_subset_of_eq' H).left

-- src/bvm.lean:402


-- src/bvm.lean:406


-- src/bvm.lean:413


-- src/bvm.lean:472


-- src/bvm.lean:476


-- src/bvm.lean:478
lemma bv_rw {x y : bSet 𝔹} (H : x =ᴮ y = ⊤) (ϕ : bSet 𝔹 → 𝔹)
    {h_congr : ∀ x y, x =ᴮ y ⊓ ϕ x ≤ ϕ y} : ϕ y = ϕ x := by
  apply le_antisymm
  · -- ϕ y ≤ ϕ x: use h_congr y x with y =ᴮ x = ⊤
    have : y =ᴮ x = ⊤ := by rw [bv_eq_symm]; exact H
    calc ϕ y ≤ ⊤ ⊓ ϕ y := by simp
      _ = (y =ᴮ x) ⊓ ϕ y := by rw [this]
      _ ≤ ϕ x := h_congr y x
  · -- ϕ x ≤ ϕ y: use h_congr x y with x =ᴮ y = ⊤
    calc ϕ x ≤ ⊤ ⊓ ϕ x := by simp
      _ = (x =ᴮ y) ⊓ ϕ x := by rw [H]
      _ ≤ ϕ y := h_congr x y

-- src/bvm.lean:485


-- src/bvm.lean:493


-- src/bvm.lean:504


-- src/bvm.lean:514


-- src/bvm.lean:518


-- src/bvm.lean:531


-- src/bvm.lean:544


-- src/bvm.lean:549


-- src/bvm.lean:555


-- src/bvm.lean:560


-- src/bvm.lean:563


-- src/bvm.lean:566


-- src/bvm.lean:576


-- src/bvm.lean:587


-- src/bvm.lean:603


-- src/bvm.lean:616


-- src/bvm.lean:626


-- src/bvm.lean:634


-- src/bvm.lean:639


-- src/bvm.lean:642


-- src/bvm.lean:645


-- src/bvm.lean:648


-- src/bvm.lean:651


-- src/bvm.lean:654


-- src/bvm.lean:657


-- src/bvm.lean:660


-- src/bvm.lean:668


-- src/bvm.lean:676


-- src/bvm.lean:684


-- src/bvm.lean:687


-- src/bvm.lean:690


-- src/bvm.lean:693


-- src/bvm.lean:698


-- src/bvm.lean:702 (dropping the meta-tactic autoParam on H and H')


-- src/bvm.lean:712


-- src/bvm.lean:719


-- src/bvm.lean:723
@[reducible] def b_setoid (Γ : 𝔹) : Setoid (bSet 𝔹) :=
  { r := bv_eq' Γ
    iseqv := ⟨fun _ => bv_refl, fun h => bv_symm h, fun h1 h2 => bv_trans h1 h2⟩ }

-- src/bvm.lean:727
lemma bv_cc_mk_iff {Γ : 𝔹} {x y : bSet 𝔹} :
    Γ ≤ x =ᴮ y ↔ (@Quotient.mk (bSet 𝔹) (b_setoid Γ) x) = (@Quotient.mk (bSet 𝔹) (b_setoid Γ) y) := by
  constructor
  · intro h; exact Quotient.sound h
  · intro h; exact Quotient.exact h

-- src/bvm.lean:729
lemma bv_cc_mk {Γ : 𝔹} {x y : bSet 𝔹} (H : Γ ≤ x =ᴮ y) :
    (@Quotient.mk (bSet 𝔹) (b_setoid Γ) x) = (@Quotient.mk (bSet 𝔹) (b_setoid Γ) y) :=
  bv_cc_mk_iff.mp H

-- src/bvm.lean:732
def b_setoid_mem (Γ : 𝔹) :
    Quotient (b_setoid Γ) → Quotient (b_setoid Γ) → Prop :=
  Quotient.lift₂ (fun x y => Γ ≤ x ∈ᴮ y)
    (by intros a₁ b₁ a₂ b₂ H_eqv₁ H_eqv₂
        apply propext; constructor <;> intro H
        · exact mem_congr H_eqv₁ H_eqv₂ H
        · exact mem_congr (bv_symm H_eqv₁) (bv_symm H_eqv₂) H)

-- src/bvm.lean:742


-- src/bvm.lean:746


-- ============================================================
-- Task 10b: src/bvm.lean lines 750-1400
-- is_definite, empty lemmas, insert1 congr, singletons,
-- mixture, mixing_lemma, smallness, well_ordering,
-- mixing_corollaries, smallness', cores
-- ============================================================

-- src/bvm.lean:817


-- src/bvm.lean:819


-- src/bvm.lean:825


-- src/bvm.lean:828
lemma empty_spec {x : bSet 𝔹} {Γ : 𝔹} : Γ ≤ (x ∈ᴮ ∅)ᶜ := by
  have : x ∈ᴮ ∅ = ⊥ := by rw [mem_unfold]; exact exists_over_empty _
  rw [this, compl_bot]; exact le_top

-- src/bvm.lean:830


-- src/bvm.lean:833


-- src/bvm.lean:839


-- src/bvm.lean:845


-- src/bvm.lean:852


-- src/bvm.lean:842


-- src/bvm.lean:855


/-! ### singleton lemmas -/

-- src/bvm.lean:860


-- src/bvm.lean:863


-- src/bvm.lean:874


-- src/bvm.lean:877


-- src/bvm.lean:879


-- src/bvm.lean:881


-- src/bvm.lean:883


-- src/bvm.lean:885


/-! ### mixture / mixing lemma -/

-- src/bvm.lean:899


-- src/bvm.lean:904


-- src/bvm.lean:908


-- src/bvm.lean:921


-- src/bvm.lean:925


-- src/bvm.lean:933


-- src/bvm.lean:914
lemma two_term_mixture_h_star (a₁ a₂ : 𝔹) (h_anti : a₁ ⊓ a₂ = ⊥) (u₁ u₂ : bSet 𝔹) :
    ∀ i j : ULift Bool, (bool_map a₁ a₂) i ⊓ (bool_map a₁ a₂) j ≤
      (bool_map u₁ u₂) i =ᴮ (bool_map u₁ u₂) j := by
  intro ⟨bi⟩ ⟨bj⟩
  cases bi <;> cases bj <;> simp [bool_map, bv_eq_refl]
  · rw [h_anti]; exact bot_le
  · rw [inf_comm, h_anti]; exact bot_le

-- src/bvm.lean:937 — Mixing Lemma


-- src/bvm.lean:954


-- src/bvm.lean:957
lemma mixing_lemma_two_term (a₁ a₂ : 𝔹) (h_anti : a₁ ⊓ a₂ = ⊥) (u₁ u₂ : bSet 𝔹) :
    a₁ ≤ (two_term_mixture a₁ a₂ h_anti u₁ u₂ =ᴮ u₁) ∧
    a₂ ≤ (two_term_mixture a₁ a₂ h_anti u₁ u₂ =ᴮ u₂) := by
  have h := mixing_lemma' (bool_map a₁ a₂) (bool_map u₁ u₂)
    (two_term_mixture_h_star a₁ a₂ h_anti u₁ u₂)
  exact ⟨h ⟨false⟩, h ⟨true⟩⟩

/-! ### smallness -/

section smallness
variable {ϕ : bSet 𝔹 → 𝔹}

-- src/bvm.lean:988


-- src/bvm.lean:992


-- src/bvm.lean:995


-- src/bvm.lean:998


-- src/bvm.lean:1007


/-! ### well_ordering -/

section well_ordering
variable {α : Type*} (r : α → α → Prop) [IsWellOrder α r]
local infix:50 " ≺ " => r

-- src/bvm.lean:1013


-- src/bvm.lean:1015


-- src/bvm.lean:1017


end well_ordering

variable (r : type (@B_small_witness _ _ ϕ) → type (@B_small_witness _ _ ϕ) → Prop)
variable [IsWellOrder (type (@B_small_witness _ _ ϕ)) r]
local infix:50 " ≺ " => r

-- src/bvm.lean:1029


-- src/bvm.lean:1036


-- src/bvm.lean:1045


-- src/bvm.lean:1048


-- src/bvm.lean:1050


-- src/bvm.lean:1053


-- src/bvm.lean:1060


-- src/bvm.lean:1075
-- Note: the Lean 3 `antichain` means pairwise inf = ⊥, which is exactly witness_antichain_index.
-- The Lean 4 IsAntichain (· ≤ ·) is a different (unprovable here) notion, so we state the
-- correct pairwise-disjoint version.


-- src/bvm.lean:1082


-- src/bvm.lean:1085


end smallness

/-! ### maximum principle and AE_convert -/

-- src/bvm.lean:1107


-- src/bvm.lean:1131


-- src/bvm.lean:1134


-- src/bvm.lean:1138


-- src/bvm.lean:1141


-- src/bvm.lean:1155


-- src/bvm.lean:1164
lemma AE_convert' (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹) (h_congr : ∀ z, B_ext (fun x => ϕ z x))
    (x : bSet 𝔹) :
    ∀ v : bSet 𝔹, ∃ w : bSet 𝔹, ∀ {Γ : 𝔹},
      (Γ ≤ ⨅ z, z ∈ᴮ x ⟹ ⨆ w, ϕ z w) → Γ ≤ v ∈ᴮ x → Γ ≤ ϕ v w := by
  intro v
  obtain ⟨u, Hu⟩ := maximum_principle (fun y => ϕ v y) (h_congr v)
  exact ⟨u, fun H_AE H_mem => by
    rw [← Hu]
    exact le_trans (le_inf (le_trans H_AE (iInf_le _ v)) H_mem) bv_imp_elim⟩

/-! ### mixing corollaries -/

section mixing_corollaries

-- src/bvm.lean:1175-1208
variable (X u₁ u₂ : bSet 𝔹) (a₁ a₂ : 𝔹) (h_anti : a₁ ⊓ a₂ = ⊥) (h_partition : a₁ ⊔ a₂ = ⊤)

-- src/bvm.lean:1178
include h_partition in
lemma two_term_mixture_mem_top (h₁ : u₁ ∈ᴮ X = ⊤) (h₂ : u₂ ∈ᴮ X = ⊤) :
    two_term_mixture a₁ a₂ h_anti u₁ u₂ ∈ᴮ X = ⊤ := by
  apply top_unique
  set U := two_term_mixture a₁ a₂ h_anti u₁ u₂
  have mixing := mixing_lemma_two_term a₁ a₂ h_anti u₁ u₂
  -- ⊤ = a₁ ⊔ a₂ ≤ (U =ᴮ u₁) ⊔ (U =ᴮ u₂) ≤ U ∈ᴮ X
  calc ⊤ = a₁ ⊔ a₂ := by rw [h_partition]
    _ ≤ (U =ᴮ u₁) ⊔ (U =ᴮ u₂) := sup_le_sup mixing.1 mixing.2
    _ ≤ U ∈ᴮ X := bv_or_elim
        (by calc U =ᴮ u₁ = u₁ =ᴮ U := bv_eq_symm
              _ ≤ u₁ =ᴮ U ⊓ u₁ ∈ᴮ X := le_inf le_rfl (h₁ ▸ le_top)
              _ ≤ U ∈ᴮ X := subst_congr_mem_left)
        (by calc U =ᴮ u₂ = u₂ =ᴮ U := bv_eq_symm
              _ ≤ u₂ =ᴮ U ⊓ u₂ ∈ᴮ X := le_inf le_rfl (h₂ ▸ le_top)
              _ ≤ U ∈ᴮ X := subst_congr_mem_left)

-- src/bvm.lean:1192
include h_partition in
lemma two_term_mixture_subset_top (H : a₁ = u₂ ⊆ᴮ u₁) :
    ⊤ ≤ u₂ ⊆ᴮ (two_term_mixture a₁ a₂ h_anti u₁ u₂) := by
  set U := two_term_mixture a₁ a₂ h_anti u₁ u₂
  have mixing := mixing_lemma_two_term a₁ a₂ h_anti u₁ u₂
  have h_eq₁ : a₁ ≤ u₁ =ᴮ U := mixing.1.trans (le_of_eq bv_eq_symm)
  have h_eq₂ : a₂ ≤ u₂ =ᴮ U := mixing.2.trans (le_of_eq bv_eq_symm)
  rw [subset_unfold', le_iInf_iff]
  intro w
  rw [← deduction, top_inf_eq]
  -- Goal: w ∈ᴮ u₂ ≤ w ∈ᴮ U
  -- From H: a₁ ⊓ w ∈ᴮ u₂ ≤ w ∈ᴮ u₁ (subset definition)
  have h_mem_u₂_le_u₁ : a₁ ⊓ w ∈ᴮ u₂ ≤ w ∈ᴮ u₁ := by
    have hsub : (u₂ ⊆ᴮ u₁) ⊓ w ∈ᴮ u₂ ≤ w ∈ᴮ u₁ := by
      rw [subset_unfold']
      exact le_trans (le_inf (inf_le_left.trans (iInf_le _ w)) inf_le_right) bv_imp_elim
    rw [H]; exact hsub
  -- Decompose: w ∈ᴮ u₂ = (a₁ ⊔ a₂) ⊓ w ∈ᴮ u₂ = (a₁ ⊓ w ∈ᴮ u₂) ⊔ (a₂ ⊓ w ∈ᴮ u₂)
  calc w ∈ᴮ u₂
      = (a₁ ⊔ a₂) ⊓ w ∈ᴮ u₂ := by rw [h_partition, top_inf_eq]
    _ = a₁ ⊓ w ∈ᴮ u₂ ⊔ a₂ ⊓ w ∈ᴮ u₂ := inf_sup_right a₁ a₂ _
    _ ≤ w ∈ᴮ U :=
        sup_le
          -- a₁ case: a₁ ⊓ w ∈ᴮ u₂ ≤ w ∈ᴮ u₁, then (u₁ =ᴮ U) ⊓ w ∈ᴮ u₁ ≤ w ∈ᴮ U
          (le_trans (le_inf (inf_le_left.trans h_eq₁) h_mem_u₂_le_u₁) subst_congr_mem_right)
          -- a₂ case: a₂ ⊓ w ∈ᴮ u₂ ≤ (u₂ =ᴮ U) ⊓ w ∈ᴮ u₂ ≤ w ∈ᴮ U
          (le_trans (le_inf (inf_le_left.trans h_eq₂) inf_le_right) subst_congr_mem_right)

end mixing_corollaries

/-! ### core_aux_lemma -/

-- src/bvm.lean:1210
lemma core_aux_lemma (ϕ : bSet 𝔹 → 𝔹) (h_congr : ∀ x y, x =ᴮ y ⊓ ϕ x ≤ ϕ y)
    (h_definite : (⨆ (w : bSet 𝔹), ϕ w) = ⊤) (v : bSet 𝔹) :
    ∃ u : bSet 𝔹, ϕ u = ⊤ ∧ ϕ v = u =ᴮ v := by
  obtain ⟨w, H_w⟩ := maximum_principle ϕ h_congr
  have H_w_eq : ϕ w = ⊤ := by rw [← H_w, h_definite]
  set b := ϕ v with hb
  have h_inf : b ⊓ bᶜ = ⊥ := inf_compl_eq_bot
  set U := two_term_mixture b bᶜ h_inf v w with hU
  have mixing := mixing_lemma_two_term b bᶜ h_inf v w
  -- mixing.1 : b ≤ U =ᴮ v, mixing.2 : bᶜ ≤ U =ᴮ w
  have hm1 : b ≤ U =ᴮ v := mixing.1
  have hm2 : bᶜ ≤ U =ᴮ w := mixing.2
  have h_U_eq_v : U =ᴮ v = v =ᴮ U := bv_eq_symm
  have h_U_eq_w : U =ᴮ w = w =ᴮ U := bv_eq_symm
  have h_phi_U : ϕ U = ⊤ := by
    apply top_unique; rw [← sup_compl_eq_top]; apply sup_le
    · exact (le_inf (hm1.trans (le_of_eq h_U_eq_v)) le_rfl).trans (h_congr v U)
    · exact (le_inf (hm2.trans (le_of_eq h_U_eq_w)) (H_w_eq ▸ le_top)).trans (h_congr w U)
  refine ⟨U, h_phi_U, ?_⟩
  apply le_antisymm
  · -- ϕ v = b ≤ U =ᴮ v
    exact hm1
  · -- U =ᴮ v ≤ ϕ v: from h_congr U v: U =ᴮ v ⊓ ϕ U ≤ ϕ v, ϕ U = ⊤
    have := h_congr U v; rw [h_phi_U, inf_top_eq] at this; exact this

-- src/bvm.lean:1229
lemma core_aux_lemma2 (ϕ ψ : bSet 𝔹 → 𝔹) (h_congrϕ : ∀ x y, x =ᴮ y ⊓ ϕ x ≤ ϕ y)
    (h_congrψ : ∀ x y, x =ᴮ y ⊓ ψ x ≤ ψ y) (h_sub : ∀ u, ϕ u = ⊤ → ψ u = ⊤)
    (h_definite : (⨆ (w : bSet 𝔹), ϕ w) = ⊤) :
    (⨅ (x : bSet 𝔹), ϕ x ⟹ ψ x) = ⊤ := by
  apply top_unique; apply le_iInf; intro x
  rw [← deduction, top_inf_eq]
  obtain ⟨u, h₁, h₂⟩ := core_aux_lemma ϕ h_congrϕ h_definite x
  have hψu : ψ u = ⊤ := h_sub u h₁
  -- ϕ x = u =ᴮ x, so need u =ᴮ x ≤ ψ x
  rw [h₂]
  calc u =ᴮ x
      = u =ᴮ x ⊓ ψ u := by rw [hψu, inf_top_eq]
    _ ≤ ψ x := h_congrψ u x

/-! ### smallness' -/

section smallness'
variable {α : Type u} (ϕ' : bSet 𝔹 → α)

-- src/bvm.lean:1243


end smallness'

/-! ### cores -/

section cores

-- src/bvm.lean:1250


-- src/bvm.lean:1253


-- src/bvm.lean:1256


-- src/bvm.lean:1262


-- src/bvm.lean:1272


-- src/bvm.lean:1282


-- src/bvm.lean:1285
lemma core.mk_ϕ_inj (u : bSet 𝔹) (x y : bSet 𝔹)
    (h₁ : x ∈ᴮ u = ⊤) (h₂ : y ∈ᴮ u = ⊤) (H : core.mk_ϕ u x = core.mk_ϕ u y) :
    x =ᴮ y = ⊤ := by
  -- H : ∀ a, u.bval a ⊓ x =ᴮ u.func a = u.bval a ⊓ y =ᴮ u.func a
  have H' := congr_fun H  -- H' : ∀ a, core.mk_ϕ u x a = core.mk_ϕ u y a
  simp only [core.mk_ϕ] at H'
  -- H' a : u.bval a ⊓ x =ᴮ u.func a = u.bval a ⊓ y =ᴮ u.func a
  apply top_unique
  -- ⊤ ≤ x =ᴮ y
  -- From h₁: ⊤ ≤ x ∈ u = ⨆ a, u.bval a ⊓ x =ᴮ u.func a
  rw [← h₁, mem_unfold]
  apply iSup_le; intro a
  -- u.bval a ⊓ x =ᴮ u.func a ≤ x =ᴮ y
  -- Chain: ≤ x =ᴮ u.func a ⊓ u.func a =ᴮ y ≤ x =ᴮ y
  calc u.bval a ⊓ x =ᴮ u.func a
      ≤ x =ᴮ u.func a ⊓ u.func a =ᴮ y := by
          apply le_inf inf_le_right
          -- u.bval a ⊓ x =ᴮ u.func a ≤ u.func a =ᴮ y
          calc u.bval a ⊓ x =ᴮ u.func a
              = u.bval a ⊓ y =ᴮ u.func a := H' a
            _ ≤ y =ᴮ u.func a := inf_le_right
            _ = u.func a =ᴮ y := bv_eq_symm
    _ ≤ x =ᴮ y := bv_eq_trans

-- src/bvm.lean:1296


-- src/bvm.lean:1299


-- src/bvm.lean:1301


-- src/bvm.lean:1303
lemma core.S'_spec (u : bSet 𝔹) (x : core.mk_ϕ u '' Set.univ) :
    core.mk_ϕ u (core.S' u x) = x.val :=
  (fiber_lift' (core.mk_ϕ u) x).2

-- src/bvm.lean:1306


-- src/bvm.lean:1309


-- src/bvm.lean:1320


-- src/bvm.lean:1331


-- src/bvm.lean:1334


-- src/bvm.lean:1337
lemma core.mk (u : bSet 𝔹) : ∃ α : Type u, ∃ S : α → bSet 𝔹, core u S := by
  -- α = Quotient (core.S''_setoid u), S = core.mk_aux u
  refine ⟨Quotient (@core.S''_setoid 𝔹 _ u), core.mk_aux u, ?_, ?_⟩
  · -- Part 1: ∀ x, core.mk_aux u x ∈ u = ⊤
    intro x
    -- core.mk_aux u x = core.S'' u (Quotient.out x)
    -- Quotient.out x : core.α_S'' u, and core.α_S'' u is {i // core.S' u i ∈ u = ⊤}
    exact (Quotient.out x).property
  · -- Part 2: ∀ y, y ∈ u = ⊤ → ∃! x, y =ᴮ core.mk_aux u x = ⊤
    intro y H_y
    -- y' = core.S' u (image_mk y), which is a bSet with the same mk_ϕ as y
    let y' := core.S' u (image_mk y)
    -- core.mk_ϕ u y = core.mk_ϕ u y'  (by core.S'_spec)
    have H_y' : core.mk_ϕ u y = core.mk_ϕ u y' := (core.S'_spec u (image_mk y)).symm
    -- y' ∈ u = ⊤: since mk_ϕ u y = mk_ϕ u y', y ∈ u ⟺ y' ∈ u
    have H_y'2 : y' ∈ᴮ u = ⊤ := by
      simp only [mem_unfold]
      apply top_unique
      rw [← H_y, mem_unfold]
      apply iSup_le; intro a
      -- u.bval a ⊓ y =ᴮ u.func a = u.bval a ⊓ y' =ᴮ u.func a (from H_y')
      have := congr_fun H_y' a
      simp only [core.mk_ϕ] at this
      rw [this]; exact le_iSup (fun i => u.bval i ⊓ y' =ᴮ u.func i) a
    -- Package y' as an element of core.α_S''
    let y_q : core.α_S'' u := ⟨image_mk y, H_y'2⟩
    -- y'' = core.mk_aux u ⟦y_q⟧
    let y'' := core.mk_aux u ⟦y_q⟧
    -- y'' =ᴮ y' = ⊤: from Quotient.mk_out applied to y_q
    have H_y'' : y'' =ᴮ y' = ⊤ := by
      -- Quotient.mk_out y_q : (core.S''_setoid u).r (⟦y_q⟧.out) y_q
      -- i.e., pullback_eq_rel (core.S'' u) core.bv_eq_top (⟦y_q⟧.out) y_q
      -- i.e., core.S'' u (⟦y_q⟧.out) =ᴮ core.S'' u y_q = ⊤
      -- i.e., core.mk_aux u ⟦y_q⟧ =ᴮ y' = ⊤
      exact Quotient.mk_out y_q
    -- y =ᴮ y' = ⊤: from core.mk_ϕ_inj using H_y'
    have H₃ : y =ᴮ y' = ⊤ := core.mk_ϕ_inj u y y' H_y H_y'2 H_y'
    -- y =ᴮ y'' = ⊤: chain through y'
    have H₁ : y =ᴮ y'' = ⊤ := by
      apply top_unique
      calc (⊤ : 𝔹) ≤ y =ᴮ y' ⊓ y' =ᴮ y'' := by
              rw [H₃, show y' =ᴮ y'' = ⊤ from by rw [bv_eq_symm]; exact H_y'']; simp
        _ ≤ y =ᴮ y'' := bv_eq_trans
    -- Existence: use ⟦y_q⟧ as the witness
    refine ⟨⟦y_q⟧, H₁, ?_⟩
    -- Uniqueness: if y =ᴮ core.mk_aux u i = ⊤, then i = ⟦y_q⟧
    intro i H_y'''
    -- Show core.mk_aux u i =ᴮ y' = ⊤
    suffices h : core.mk_aux u i =ᴮ y' = ⊤ by
      -- Then core.mk_aux u i =ᴮ y'' = ⊤ (chain through y')
      have hiy'' : core.mk_aux u i =ᴮ y'' = ⊤ := by
        apply top_unique
        calc (⊤ : 𝔹) ≤ core.mk_aux u i =ᴮ y' ⊓ y' =ᴮ y'' := by
                rw [h, show y' =ᴮ y'' = ⊤ from by rw [bv_eq_symm]; exact H_y'']; simp
          _ ≤ core.mk_aux u i =ᴮ y'' := bv_eq_trans
      -- Now: core.S'' u (Quotient.out i) =ᴮ core.S'' u (Quotient.out ⟦y_q⟧) = ⊤
      -- This means (core.S''_setoid u).r (Quotient.out i) (Quotient.out ⟦y_q⟧)
      -- So ⟦Quotient.out i⟧ = ⟦Quotient.out ⟦y_q⟧⟧ (by Quotient.sound)
      -- And i = ⟦Quotient.out ⟦y_q⟧⟧ = ⟦y_q⟧ (by Quotient.out_eq)
      have hrel : (core.S''_setoid u).r
          (@Quotient.out _ (core.S''_setoid u) i)
          (@Quotient.out _ (core.S''_setoid u) ⟦y_q⟧) := by
        -- goal unfolds to: core.S'' u (Quotient.out i) =ᴮ core.S'' u (Quotient.out ⟦y_q⟧) = ⊤
        -- i.e., core.mk_aux u i =ᴮ y'' = ⊤, which is hiy''
        show core.bv_eq_top (core.S'' u _) (core.S'' u _)
        simp only [core.bv_eq_top, core.S'', core.mk_aux] at hiy'' ⊢
        exact hiy''
      have heq : ⟦(@Quotient.out _ (core.S''_setoid u) i)⟧ =
                 ⟦(@Quotient.out _ (core.S''_setoid u) ⟦y_q⟧)⟧ :=
        Quotient.sound hrel
      rw [Quotient.out_eq, Quotient.out_eq] at heq
      exact heq
    -- Prove core.mk_aux u i =ᴮ y' = ⊤
    apply top_unique
    rw [show (⊤ : 𝔹) = core.mk_aux u i =ᴮ y ⊓ y =ᴮ y' by
      rw [show core.mk_aux u i =ᴮ y = ⊤ by rw [bv_eq_symm]; exact H_y''', H₃]; simp]
    exact bv_eq_trans

-- src/bvm.lean:1376


-- src/bvm.lean:1379


-- src/bvm.lean:1382


-- src/bvm.lean:1384


-- src/bvm.lean:1387


-- src/bvm.lean:1392


-- src/bvm.lean:1397


-- src/bvm.lean:1424
-- (these lemmas have complex `letI` formulations in Lean 3; skipped as auxiliary)


-- src/bvm.lean:1427
lemma subset'_unfold {u : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} {h : core u S} {a₁ a₂ : α} :
    subset' h a₁ a₂ ↔ S a₁ ⊆ᴮ S a₂ = ⊤ := Iff.rfl

-- src/bvm.lean:1430


-- src/bvm.lean:1432


-- src/bvm.lean:1435


-- src/bvm.lean:1438


-- src/bvm.lean:1443


-- src/bvm.lean:1450
lemma empty_iff_forall_not_mem {u : bSet 𝔹} {Γ : 𝔹} :
    Γ ≤ u =ᴮ ∅ ↔ Γ ≤ ⨅ x, (x ∈ᴮ u)ᶜ := by
  -- Key: (u =ᴮ ∅)ᶜ = ⨆ x, x ∈ u (from nonempty_iff_exists_mem)
  -- So u =ᴮ ∅ = (⨆ x, x ∈ u)ᶜ = ⨅ x, (x ∈ u)ᶜ (by compl_iSup)
  have h_eq : (u =ᴮ ∅ : 𝔹) = ⨅ x, (x ∈ᴮ u)ᶜ := by
    have h_compl : (u =ᴮ ∅ : 𝔹)ᶜ = ⨆ x, x ∈ᴮ u :=
      le_antisymm (nonempty_iff_exists_mem.mp le_rfl)
                  (nonempty_iff_exists_mem.mpr le_rfl)
    calc (u =ᴮ ∅ : 𝔹) = ((u =ᴮ ∅ : 𝔹)ᶜ)ᶜ := compl_compl _ |>.symm
      _ = (⨆ x, x ∈ᴮ u)ᶜ := by rw [h_compl]
      _ = ⨅ x, (x ∈ᴮ u)ᶜ := compl_iSup
  rw [h_eq]

-- src/bvm.lean:1459
lemma core_aux_lemma3 (u : bSet 𝔹) (h_nonempty : (u =ᴮ ∅)ᶜ = ⊤) {α : Type u} (S : α → bSet 𝔹)
    (h_core : core u S) : ∀ x, ∃ y ∈ S '' Set.univ, x =ᴮ y = x ∈ᴮ u := by
  intro x
  -- Apply core_aux_lemma with ϕ = (· ∈ u)
  have h_congr : ∀ a b : bSet 𝔹, a =ᴮ b ⊓ a ∈ᴮ u ≤ b ∈ᴮ u :=
    fun a b => subst_congr_mem_left
  have h_definite : (⨆ (w : bSet 𝔹), w ∈ᴮ u) = ⊤ :=
    top_unique (le_trans (h_nonempty ▸ le_rfl) (exists_mem_of_nonempty u le_rfl))
  obtain ⟨y, h₁, h₂⟩ := core_aux_lemma (fun z => z ∈ᴮ u) h_congr h_definite x
  -- y ∈ u = ⊤, x ∈ u = y =ᴮ x
  -- Use h_core to find y' : α with y =ᴮ S y' = ⊤
  obtain ⟨y', H_y'_eq, -⟩ := h_core.2 y h₁
  -- Return S y'
  refine ⟨S y', Set.mem_image_of_mem _ (Set.mem_univ _), ?_⟩
  -- Show x =ᴮ S y' = x ∈ u
  -- From h₂: x ∈ u = y =ᴮ x
  -- From H_y'_eq: y =ᴮ S y' = ⊤, so bv_rw gives x =ᴮ S y' = x =ᴮ y
  -- And bv_eq_symm gives x =ᴮ y = y =ᴮ x
  -- So x =ᴮ S y' = y =ᴮ x = x ∈ u
  have h_rw : x =ᴮ S y' = x =ᴮ y := by
    apply bv_rw H_y'_eq (fun z => x =ᴮ z)
    intro a b
    rw [inf_comm]; exact bv_eq_trans
  rw [h_rw, bv_eq_symm, h₂]

-- src/bvm.lean:1470
lemma core_mem_of_mem_image {u y : bSet 𝔹} {α : Type u} {S : α → bSet 𝔹} (h_core : core u S) :
    y ∈ S '' Set.univ → y ∈ᴮ u = ⊤ := by
  rintro ⟨a, -, rfl⟩
  exact h_core.1 a

end cores

section check_names

/-! `check` is the canonical embedding of PSet into bSet.
Note that a check-name is not only definite, but recursively definite. -/

-- src/bvm.lean:1479


-- Postfix notation to match Lean 3 `̌ ` postfix notation

-- src/bvm.lean:1484


-- src/bvm.lean:1487


-- src/bvm.lean:1491


-- src/bvm.lean:1494 (this is trivially true in Lean 4)

-- src/bvm.lean:1497


-- src/bvm.lean:1500


-- src/bvm.lean:1503


-- src/bvm.lean:1506


-- src/bvm.lean:1509


-- src/bvm.lean:1512


-- src/bvm.lean:1516


-- src/bvm.lean:1519


-- src/bvm.lean:1521


-- src/bvm.lean:1523


-- src/bvm.lean:1527


-- src/bvm.lean:1530


-- src/bvm.lean:1536


-- src/bvm.lean:1544


-- src/bvm.lean:1556


-- src/bvm.lean:1560
lemma check_eq {x y : PSet} {Γ : 𝔹} (H : PSet.Equiv x y) :
    (Γ : 𝔹) ≤ check x =ᴮ check y :=
  check_bv_eq H

-- src/bvm.lean:1564


-- src/bvm.lean:1573
lemma check_bv_eq_dichotomy (x y : PSet) :
    (check x : bSet 𝔹) =ᴮ check y = (⊤ : 𝔹) ∨ (check x : bSet 𝔹) =ᴮ check y = (⊥ : 𝔹) := by
  classical
  by_cases h : PSet.Equiv x y
  · left; exact check_bv_eq_top_of_equiv h
  · right; exact check_bv_eq_bot_of_not_equiv h

-- src/bvm.lean:1581
lemma check_bv_eq_iff {x y : PSet} :
    PSet.Equiv x y ↔ (check x : bSet 𝔹) =ᴮ check y = (⊤ : 𝔹) := by
  constructor
  · exact check_bv_eq_top_of_equiv
  · intro h
    classical
    by_contra hne
    have hbot : (check x : bSet 𝔹) =ᴮ check y = (⊥ : 𝔹) := check_bv_eq_bot_of_not_equiv hne
    rw [hbot] at h; exact absurd h (by simp)

-- src/bvm.lean:1600


-- src/bvm.lean:1609


-- src/bvm.lean:1612
lemma check_bv_eq_nonzero_iff_eq_top {x y : PSet} :
    (⊥ : 𝔹) < check x =ᴮ check y ↔ (check x : bSet 𝔹) =ᴮ check y = (⊤ : 𝔹) :=
  ⟨fun H => by
    rcases @check_bv_eq_dichotomy 𝔹 _ x y with h | h
    · exact h
    · rw [h] at H; exact absurd H (lt_irrefl _),
   fun H => by rw [H]; exact nontrivial_bot_lt_top⟩

-- src/bvm.lean:1619
lemma check_eq_reflect {x y : PSet} {Γ : 𝔹} (H_lt : ⊥ < Γ)
    (H_mem : Γ ≤ check x =ᴮ check y) : PSet.Equiv x y :=
  check_bv_eq_iff.mpr (check_bv_eq_nonzero_iff_eq_top.mp (lt_of_lt_of_le H_lt H_mem))

-- src/bvm.lean:1625


-- src/bvm.lean:1628
lemma mem_check_witness {y x : PSet.{u}} {Γ : 𝔹} (h_nonzero : ⊥ < Γ)
    (H : Γ ≤ check y ∈ᴮ check x) : ∃ i : x.Type, Γ ≤ check y =ᴮ check (x.Func i) := by
  rw [mem_unfold] at H
  simp only [check_bval_top, top_inf_eq, check_func] at H
  -- H : Γ ≤ ⨆ i, check y =ᴮ check (x.Func (check_cast i))
  obtain ⟨i, hi⟩ := supr_eq_Gamma_max h_nonzero H (h_bounded := fun a H_neg => by
    rcases @check_bv_eq_dichotomy 𝔹 _ y (x.Func (check_cast a)) with h | h
    · exact absurd (h ▸ le_top) H_neg
    · exact h)
  exact ⟨check_cast i, hi⟩

-- src/bvm.lean:1640
lemma check_mem_iff {x y : PSet} :
    x ∈ y ↔ (check x : bSet 𝔹) ∈ᴮ check y = (⊤ : 𝔹) := by
  constructor
  · intro H
    cases y
    rename_i β B
    rw [← top_le_iff]
    simp only [PSet.mem_iff] at H
    obtain ⟨b, hb⟩ := H
    apply bv_use b
    exact le_inf (by simp) (check_bv_eq hb)
  · intro H
    cases y
    rename_i β B
    rw [← top_le_iff] at H
    obtain ⟨i, hi⟩ := mem_check_witness (by simp) H
    have hi' : (check x : bSet 𝔹) =ᴮ check (B i) = ⊤ := by rwa [top_le_iff] at hi
    exact ⟨i, check_bv_eq_iff.mpr hi'⟩

-- src/bvm.lean:1650
lemma not_check_mem_iff {x y : PSet} :
    x ∉ y ↔ (check x : bSet 𝔹) ∈ᴮ check y = (⊥ : 𝔹) := by
  constructor
  · intro H
    -- x ∉ y means ∀ b, ¬ PSet.Equiv x (y.Func b)
    have H' : ∀ b : y.Type, ¬ PSet.Equiv x (y.Func b) := fun b hE => H ⟨b, hE⟩
    rw [← le_bot_iff, mem_unfold, iSup_le_iff]
    intro i
    simp only [check_bval_top, check_func, top_inf_eq]
    exact le_of_eq (check_bv_eq_bot_of_not_equiv (H' (check_cast i)))
  · intro H h_mem
    have htop := @check_mem_iff 𝔹 _ x y |>.mp h_mem
    rw [H] at htop
    exact absurd htop (by simp)

-- src/bvm.lean:1662
lemma check_not_mem {x y : PSet} : x ∉ y → ∀ {Γ : 𝔹}, Γ ≤ check x ∈ᴮ check y → Γ ≤ ⊥ := by
  intro H
  have H' : (check x : bSet 𝔹) ∈ᴮ check y = ⊥ := not_check_mem_iff.mp H
  intros Γ HΓ
  rwa [← H']

-- src/bvm.lean:1665
lemma check_mem_dichotomy (x y : PSet) :
    (check x : bSet 𝔹) ∈ᴮ check y = (⊤ : 𝔹) ∨ (check x : bSet 𝔹) ∈ᴮ check y = (⊥ : 𝔹) := by
  classical
  by_cases h : x ∈ y
  · left; exact check_mem_iff.mp h
  · right; exact not_check_mem_iff.mp h

-- src/bvm.lean:1671
lemma check_mem_nonzero_iff_eq_top {x y : PSet} :
    (⊥ : 𝔹) < (check x : bSet 𝔹) ∈ᴮ check y ↔ (check x : bSet 𝔹) ∈ᴮ check y = (⊤ : 𝔹) := by
  constructor
  · intro H
    rcases @check_mem_dichotomy 𝔹 _ x y with h | h
    · exact h
    · rw [h] at H; exact absurd H (lt_irrefl _)
  · intro H; simp [H]

-- src/bvm.lean:1678
lemma check_mem_reflect {x y : PSet} {Γ : 𝔹} (H_lt : ⊥ < Γ)
    (H_mem : Γ ≤ (check x : bSet 𝔹) ∈ᴮ check y) : x ∈ y :=
  check_mem_iff.mpr (check_mem_nonzero_iff_eq_top.mp (lt_of_lt_of_le H_lt H_mem))

-- src/bvm.lean:1684


-- src/bvm.lean:1691


-- src/bvm.lean:1699


-- src/bvm.lean:1702


-- src/bvm.lean:1713


-- src/bvm.lean:1746
lemma instantiate_existential_over_check_aux {ϕ : bSet 𝔹 → 𝔹} (H_congr : B_ext ϕ)
    (x : PSet) {Γ} (H_nonzero : ⊥ < Γ) (H_ex : Γ ≤ ⨆ y, (y ∈ᴮ check x ⊓ ϕ y)) :
    ∃ i : x.Type, ⊥ < (ϕ (check (x.Func i)) ⊓ Γ) := by
  -- Use bounded_exists to rewrite ⨆ y, y ∈ᴮ check x ⊓ ϕ y
  -- = ⨆ i : (check x).type, (check x).bval i ⊓ ϕ ((check x).func i)
  -- = ⨆ i, ⊤ ⊓ ϕ (check (x.Func (check_cast i)))
  -- = ⨆ i, ϕ (check (x.Func (check_cast i)))
  have h_cong : ∀ a b : bSet 𝔹, a =ᴮ b ⊓ ϕ a ≤ ϕ b := H_congr
  rw [← @bounded_exists _ _ (check x) ϕ h_cong] at H_ex
  simp only [check_bval_top, top_inf_eq, check_func] at H_ex
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr H_nonzero H_ex
  exact ⟨check_cast i, by rwa [inf_comm]⟩

-- src/bvm.lean:1755
noncomputable def instantiate_existential_over_check
    {ϕ : bSet 𝔹 → 𝔹} (H_congr : B_ext ϕ) (x : PSet) {Γ}
    (H_nonzero : ⊥ < Γ) (H_ex : Γ ≤ ⨆ y, (y ∈ᴮ check x ⊓ ϕ y)) : x.Type :=
  Classical.choose (instantiate_existential_over_check_aux H_congr x H_nonzero H_ex)

-- src/bvm.lean:1762
lemma instantiate_existential_over_check_spec {ϕ : bSet 𝔹 → 𝔹} (H_congr : B_ext ϕ)
    (x : PSet) {Γ} (H_nonzero : ⊥ < Γ) (H_ex : Γ ≤ ⨆ y, (y ∈ᴮ check x ⊓ ϕ y)) :
    ⊥ < (ϕ (check (x.Func (instantiate_existential_over_check H_congr x H_nonzero H_ex))) ⊓ Γ) :=
  Classical.choose_spec (instantiate_existential_over_check_aux H_congr x H_nonzero H_ex)

-- src/bvm.lean:1766


-- src/bvm.lean:1775
/-- This corresponds to Property 4 in Moore's The method of forcing -/
lemma eq_check_of_mem_check {Γ : 𝔹} (h_nonzero : ⊥ < Γ) {x : PSet.{u}} {y : bSet 𝔹}
    (H_mem : Γ ≤ y ∈ᴮ check x) :
    ∃ (i : x.Type) (Γ' : 𝔹) (_ : ⊥ < Γ') (_ : Γ' ≤ Γ), Γ' ≤ y =ᴮ check (x.Func i) := by
  let ϕ : bSet 𝔹 → 𝔹 := fun z => y =ᴮ z
  have H_congr : B_ext ϕ := B_ext_bv_eq_right (x := y)
  have H_ex : Γ ≤ ⨆ z, z ∈ᴮ check x ⊓ ϕ z := by
    apply bv_use y; exact le_inf H_mem bv_refl
  let i : x.Type := instantiate_existential_over_check H_congr x h_nonzero H_ex
  exact ⟨i, ϕ (check (x.Func i)) ⊓ Γ,
         instantiate_existential_over_check_spec H_congr x h_nonzero H_ex,
         inf_le_right,
         inf_le_left⟩

-- src/bvm.lean:1787


end check_names

-- src/bvm.lean:1802-1836 — collect definitions (outside section to avoid section var issues)

lemma collect.func_spec
    (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, x =ᴮ y ⊓ ϕ z x ≤ ϕ z y)
    (h_congr_left : ∀ x y z, x =ᴮ y ⊓ ϕ x z ≤ ϕ y z)
    (u : bSet 𝔹) (Γ : 𝔹)
    (H : Γ ≤ ⨅ (j : u.type), u.bval j ⟹ ⨆ (z : bSet 𝔹), ϕ (u.func j) z) :
    Γ ≤ ⨅ (x : u.type), u.bval x ⟹ ϕ (u.func x) (collect.func ϕ h_congr_right u x) := by
  apply le_iInf; intro i
  rw [← deduction]
  have hspec := Classical.choose_spec (Classical.axiomOfChoice
    (AE_convert u.func u.bval ϕ (by intro z; intro xv yv; exact h_congr_right xv yv z)))
  specialize hspec i
  have hΓ_imp : Γ ≤ u.bval i ⟹ ϕ (u.func i) _ := le_trans H hspec
  rwa [← deduction] at hΓ_imp

-- src/bvm.lean:1814
lemma collect_spec₁
    (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, x =ᴮ y ⊓ ϕ z x ≤ ϕ z y)
    (h_congr_left : ∀ x y z, x =ᴮ y ⊓ ϕ x z ≤ ϕ y z)
    (u : bSet 𝔹) {Γ : 𝔹}
    (H_AE : Γ ≤ ⨅ i : u.type, u.bval i ⟹ ⨆ w, ϕ (u.func i) w) :
    Γ ≤ ⨅ (z : bSet 𝔹), z ∈ᴮ u ⟹ ⨆ w, w ∈ᴮ collect ϕ h_congr_right h_congr_left u ⊓ ϕ z w := by
  apply le_iInf; intro z
  rw [← deduction]
  -- goal: Γ ⊓ z ∈ u ≤ ⨆ w, w ∈ collect u ⊓ ϕ z w
  rw [mem_unfold, inf_iSup_eq]
  apply iSup_le; intro i
  -- context: Γ ⊓ (u.bval i ⊓ z =ᴮ u.func i)
  apply le_iSup_of_le (collect.func ϕ h_congr_right u i)
  apply le_inf
  · -- collect.func ϕ ... u i ∈ collect u
    -- collect ϕ ... u = ⟨u.type, collect.func ϕ ... u, u.bval⟩
    -- (collect ϕ ... u).bval i = u.bval i, (collect ...).func i = collect.func ...
    apply @mem_mk'' 𝔹 _ (collect ϕ h_congr_right h_congr_left u) i
    exact inf_le_right.trans inf_le_left
  · -- ϕ z (collect.func ϕ ... u i)
    -- Use h_congr_left with z =ᴮ u.func i: u.func i =ᴮ z ⊓ ϕ (u.func i) w ≤ ϕ z w
    -- From context: z =ᴮ u.func i (via inf_le_right), rw to u.func i =ᴮ z
    -- From collect.func_spec: Γ ⊓ u.bval i ≤ ϕ (u.func i) (collect.func ϕ ... u i)
    have hϕi := poset_yoneda_inv (Γ ⊓ u.bval i) bv_imp_elim
      (le_inf (inf_le_left.trans (collect.func_spec ϕ h_congr_right h_congr_left u Γ H_AE |>.trans
        (iInf_le _ i))) inf_le_right)
    -- hϕi : Γ ⊓ u.bval i ≤ ϕ (u.func i) (collect.func ϕ h_congr_right u i)
    have hΓbval : Γ ⊓ (u.bval i ⊓ z =ᴮ u.func i) ≤ Γ ⊓ u.bval i :=
      inf_le_inf_left _ inf_le_left
    have hbval : Γ ⊓ (u.bval i ⊓ z =ᴮ u.func i) ≤ ϕ (u.func i) (collect.func ϕ h_congr_right u i) :=
      hΓbval.trans hϕi
    -- now use h_congr_left to go from ϕ (u.func i) w to ϕ z w
    have heq_sym : Γ ⊓ (u.bval i ⊓ z =ᴮ u.func i) ≤ u.func i =ᴮ z := by
      calc Γ ⊓ (u.bval i ⊓ z =ᴮ u.func i) ≤ z =ᴮ u.func i := inf_le_right.trans inf_le_right
        _ ≤ u.func i =ᴮ z := le_of_eq bv_eq_symm
    exact le_trans (le_inf heq_sym hbval) (h_congr_left (u.func i) z _)

-- src/bvm.lean:1825
lemma collect_spec₂
    (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, x =ᴮ y ⊓ ϕ z x ≤ ϕ z y)
    (h_congr_left : ∀ x y z, x =ᴮ y ⊓ ϕ x z ≤ ϕ y z)
    (u : bSet 𝔹) {Γ : 𝔹}
    (H_AE : Γ ≤ ⨅ i : u.type, u.bval i ⟹ ⨆ w, ϕ (u.func i) w) :
    Γ ≤ ⨅ (w : bSet 𝔹), w ∈ᴮ collect ϕ h_congr_right h_congr_left u ⟹ ⨆ z, z ∈ᴮ u ⊓ ϕ z w := by
  apply le_iInf; intro w
  rw [← deduction]
  -- goal: Γ ⊓ w ∈ collect u ≤ ⨆ z, z ∈ u ⊓ ϕ z w
  -- collect = ⟨u.type, collect.func ϕ h_congr_right u, u.bval⟩
  -- w ∈ collect u = ⨆ i, u.bval i ⊓ w =ᴮ collect.func ϕ ... u i
  rw [mem_unfold (v := collect ϕ h_congr_right h_congr_left u), inf_iSup_eq]
  apply iSup_le; intro i
  -- context: Γ ⊓ (u.bval i ⊓ w =ᴮ collect.func ϕ ... u i)
  apply le_iSup_of_le (u.func i)
  apply le_inf
  · -- u.func i ∈ u ≥ u.bval i
    apply @mem_mk'' 𝔹 _ u i
    exact inf_le_right.trans inf_le_left
  · -- ϕ (u.func i) w
    -- From collect.func_spec at i: Γ ⊓ u.bval i ≤ ϕ (u.func i) (collect.func ϕ ... u i)
    have hϕi := poset_yoneda_inv (Γ ⊓ u.bval i) bv_imp_elim
      (le_inf (inf_le_left.trans (collect.func_spec ϕ h_congr_right h_congr_left u Γ H_AE |>.trans
        (iInf_le _ i))) inf_le_right)
    -- hϕi : Γ ⊓ u.bval i ≤ ϕ (u.func i) (collect.func ϕ h_congr_right u i)
    -- From context: w =ᴮ collect.func ϕ ... u i, so ϕ (u.func i) (collect.func ...) → ϕ (u.func i) w
    -- via h_congr_right: collect.func ... u i =ᴮ w ⊓ ϕ (u.func i) (collect.func ...) ≤ ϕ (u.func i) w
    have hbval : Γ ⊓ (u.bval i ⊓ w =ᴮ collect.func ϕ h_congr_right u i) ≤
        ϕ (u.func i) (collect.func ϕ h_congr_right u i) :=
      (inf_le_inf_left _ inf_le_left).trans hϕi
    have heq_sym : Γ ⊓ (u.bval i ⊓ w =ᴮ collect.func ϕ h_congr_right u i) ≤
        collect.func ϕ h_congr_right u i =ᴮ w :=
      (inf_le_right.trans inf_le_right).trans (le_of_eq bv_eq_symm)
    exact le_trans (le_inf heq_sym hbval) (h_congr_right _ _ _)


-- src/bvm.lean:1844
theorem bSet_axiom_of_collection (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h_congr_right : ∀ x y z, x =ᴮ y ⊓ ϕ z x ≤ ϕ z y)
    (h_congr_left : ∀ x y z, x =ᴮ y ⊓ ϕ x z ≤ ϕ y z) :
    ⊤ ≤ ⨅ u, (⨅ x, x ∈ᴮ u ⟹ ⨆ y, ϕ x y) ⟹ ⨆ v, (⨅ w, w ∈ᴮ u ⟹ ⨆ w', w' ∈ᴮ v ⊓ ϕ w w') ⊓
      ⨅ w', w' ∈ᴮ v ⟹ ⨆ w, w ∈ᴮ u ⊓ ϕ w w' := by
  apply le_iInf; intro u
  rw [← deduction, top_inf_eq]
  -- goal: (⨅ x, x ∈ u ⟹ ⨆ y, ϕ x y) ≤ ⨆ v, ...
  apply le_iSup_of_le (collect ϕ h_congr_right h_congr_left u)
  -- Derive H_AE: (⨅ x, x ∈ u ⟹ ⨆ y, ϕ x y) ≤ ⨅ i, u.bval i ⟹ ⨆ w, ϕ (u.func i) w
  have H_AE : (⨅ x, x ∈ᴮ u ⟹ ⨆ y, ϕ x y) ≤
      ⨅ (i : u.type), u.bval i ⟹ ⨆ (w : bSet 𝔹), ϕ (u.func i) w := by
    apply le_iInf; intro i
    rw [← deduction]
    calc (⨅ x, x ∈ᴮ u ⟹ ⨆ y, ϕ x y) ⊓ u.bval i
        ≤ (u.func i ∈ᴮ u ⟹ ⨆ y, ϕ (u.func i) y) ⊓ u.bval i :=
          inf_le_inf_right _ (iInf_le _ (u.func i))
      _ ≤ (u.func i ∈ᴮ u ⟹ ⨆ y, ϕ (u.func i) y) ⊓ (u.func i ∈ᴮ u) :=
          inf_le_inf_left _ (mem_mk'' le_rfl)
      _ ≤ ⨆ w, ϕ (u.func i) w := bv_imp_elim
  apply le_inf
  · exact collect_spec₁ ϕ h_congr_right h_congr_left u H_AE
  · exact collect_spec₂ ϕ h_congr_right h_congr_left u H_AE

-- src/bvm.lean:1860


-- src/bvm.lean:1871


-- src/bvm.lean:1888

/-- For every x ∈ u, x ⊆ᴮ ⋃ u. -/
-- src/bvm.lean:1915
lemma bv_union_spec'' (u : bSet 𝔹) : ⊤ ≤ ⨅ (x : bSet 𝔹), (x ∈ᴮ u) ⟹ (x ⊆ᴮ bv_union u) := by
  apply le_iInf; intro x
  rw [← deduction, top_inf_eq, subset_unfold']
  apply le_iInf; intro v
  rw [← deduction]
  -- goal: x ∈ u ⊓ v ∈ x ≤ v ∈ bv_union u
  rw [bv_union_spec_split]
  -- goal: x ∈ u ⊓ v ∈ x ≤ ⨆ y, y ∈ u ⊓ v ∈ y
  exact le_iSup_of_le x (le_inf inf_le_left inf_le_right)

-- src/bvm.lean:1971


-- src/bvm.lean:1978

-- src/bvm.lean:1993

-- src/bvm.lean:2026 (bSet_axiom_of_powerset' -- stub for downstream usage)
-- TODO: The full statement uses ⨅ (y : x.type) which has elaboration issues in Lean 4.
-- Replacing with equivalent formulation via bv_powerset_spec.
-- lemma bSet_axiom_of_powerset' {Γ : 𝔹} (u : bSet 𝔹) : ... := by sorry

-- src/bvm.lean:2080
-- Auxiliary: bv_powerset unfolds membership

lemma mem_powerset_iff {u x : bSet 𝔹} {Γ : 𝔹} : Γ ≤ x ∈ᴮ (bv_powerset u) ↔ Γ ≤ x ⊆ᴮ u :=
  bv_powerset_spec.symm

-- src/bvm.lean:2074
-- Note: direct apply le_iInf fails for bSet-indexed iInf with ⇔ involving ⊆ᴮ
-- due to elaboration issue. We use an auxiliary lemma with an explicit u argument.

-- src/bvm.lean:2091


-- src/bvm.lean:2099


-- src/bvm.lean:2102


-- src/bvm.lean:2108

-- src/bvm.lean:2122


-- src/bvm.lean:2132


-- same as mem_subset.mk_iff, but with better ordering of terms on the RHS
-- src/bvm.lean:2137

-- src/bvm.lean:2147


-- src/bvm.lean:2163


-- src/bvm.lean:2169


-- src/bvm.lean:2184


-- src/bvm.lean:2191


-- src/bvm.lean:2199
section infinity
local notation "ω'" => bSet.ω'
-- ω stands for PSet.omega throughout this section

-- src/bvm.lean:2207

lemma contains_empty_check_omega : (⊤ : 𝔹) ≤ contains_empty (check ω') := by
  simp only [contains_empty]
  -- ∅ = (check ω').func ⟨0⟩ since check_omega_func and PSet.ofNat 0 = ∅
  have h : (∅ : bSet 𝔹) = (check ω').func ⟨0⟩ := by
    simp only [check_omega_func]
    -- PSet.ofNat 0 = ∅, so check (PSet.ofNat 0) = check ∅ = ∅
    norm_cast
    simp [show PSet.ofNat 0 = ∅ from rfl, check_empty_eq_empty]
  rw [h, top_le_iff]
  exact check_mem_top

-- src/bvm.lean:2234

lemma omega_definite {n : ℕ} {Γ : 𝔹} : Γ ≤ of_nat n ∈ᴮ omega := by
  suffices h : of_nat n ∈ᴮ omega = (⊤ : 𝔹) by
    exact le_trans le_top (by rwa [top_le_iff])
  apply top_unique
  induction n with
  | zero => apply bv_use (ULift.up 0); simp
  | succ k _ => apply bv_use (ULift.up (k + 1)); simp

lemma of_nat_mem_omega {n : ℕ} {Γ : 𝔹} : Γ ≤ of_nat n ∈ᴮ omega := omega_definite

-- src/bvm.lean:2261
lemma zero_eq_empty {Γ : 𝔹} : Γ ≤ (0 : bSet 𝔹) =ᴮ ∅ := by
  change Γ ≤ of_nat 0 =ᴮ ∅
  rw [← check_empty_eq_empty]
  exact check_bv_eq (by rfl)

-- Helper: PSet-level membership gives check-level membership

-- src/bvm.lean:2270 (one_eq_singleton_zero) -- TODO: singleton notation for bSet
-- lemma one_eq_singleton_zero : Γ ≤ (1 : bSet 𝔹) =ᴮ {(0 : bSet 𝔹)} := by sorry

lemma forall_empty {Γ : 𝔹} {ϕ : bSet 𝔹 → 𝔹} : Γ ≤ ⨅ x, x ∈ᴮ ∅ ⟹ ϕ x := by
  apply le_iInf; intro x
  rw [← deduction]
  exact le_trans (bot_of_mem_empty inf_le_right) bot_le

-- src/bvm.lean:2291
theorem bSet_axiom_of_infinity' :
    (⊤ : 𝔹) ≤ (∅ ∈ᴮ omega) ⊓ (⨅ x, x ∈ᴮ omega ⟹ ⨆ y, y ∈ᴮ omega ⊓ x ∈ᴮ y) := by
  apply le_inf
  · exact contains_empty_check_omega
  · -- ⊤ ≤ ⨅ x, x ∈ᴮ omega ⟹ ⨆ y, y ∈ᴮ omega ⊓ x ∈ᴮ y
    -- For each x ∈ᴮ omega, show ⊤ ≤ ⨆ y, y ∈ᴮ omega ⊓ x ∈ᴮ y
    -- omega = check ω' = mk (ULift ℕ) (fun k => of_nat k.down) (fun _ => ⊤)
    -- x ∈ᴮ omega = ⨆ k, ⊤ ⊓ of_nat k.down =ᴮ x = ⨆ k, of_nat k.down =ᴮ x
    apply le_iInf; intro x
    rw [← deduction, top_inf_eq]
    -- x ∈ᴮ omega ≤ ⨆ y, y ∈ᴮ omega ⊓ x ∈ᴮ y
    -- Manually unfold just the LHS x ∈ᴮ omega
    rw [mem_unfold]
    apply iSup_le; intro ⟨k⟩
    rw [omega_bval, omega_func, top_inf_eq]
    -- of_nat k =ᴮ x ≤ ⨆ y, y ∈ᴮ omega ⊓ x ∈ᴮ y
    apply le_iSup_of_le (of_nat (k + 1))
    apply le_inf
    · -- of_nat k =ᴮ x ≤ of_nat (k+1) ∈ᴮ omega
      exact le_trans le_top omega_definite
    · -- x =ᴮ of_nat k ≤ x ∈ᴮ of_nat (k+1)
      -- via subst_congr_mem_left: of_nat k =ᴮ x ⊓ of_nat k ∈ᴮ of_nat(k+1) ≤ x ∈ᴮ of_nat(k+1)
      have h_kmem : (of_nat k : bSet 𝔹) ∈ᴮ of_nat (k + 1) = ⊤ := of_nat_mem_of_nat_succ k
      calc x =ᴮ of_nat k
          = of_nat k =ᴮ x := bv_eq_symm
        _ ≤ of_nat k =ᴮ x ⊓ (of_nat k : bSet 𝔹) ∈ᴮ of_nat (k + 1) :=
            le_inf le_rfl (h_kmem ▸ le_top)
        _ ≤ x ∈ᴮ of_nat (k + 1) := subst_congr_mem_left

-- example {w : bSet 𝔹} : let ϕ := fun x => ⨅ z, z ∈ᴮ w ⊓ z ⊆ᴮ x ⊓ x ⊆ᴮ z; B_ext ϕ := by simp

end infinity

-- src/bvm.lean:2310

-- src/bvm.lean:2345
-- Auxiliary statement used in regularity_aux (with Γ = ⊤)

-- src/bvm.lean:2375
section zorns_lemma

lemma B_ext_subset_or_subset_left (y : bSet 𝔹) : B_ext (fun x => x ⊆ᴮ y ⊔ y ⊆ᴮ x) :=
  B_ext_sup (h₁ := B_ext_subset_left) (h₂ := B_ext_subset_right (x := y))
lemma B_ext_subset_or_subset_right (x : bSet 𝔹) : B_ext (fun y => x ⊆ᴮ y ⊔ y ⊆ᴮ x) :=
  B_ext_sup (h₁ := B_ext_subset_right (x := x)) (h₂ := B_ext_subset_left (y := x))

lemma forall_forall_reindex (ϕ : bSet 𝔹 → bSet 𝔹 → 𝔹)
    (h₁ : ∀ x, B_ext (fun y => ϕ x y))
    (h₂ : ∀ y, B_ext (fun x => ϕ x y)) (C : bSet 𝔹) :
    (⨅ (i₁ : C.type), (C.bval i₁ ⟹ ⨅ (i₂ : C.type), (C.bval i₂ ⟹ ϕ (C.func i₁) (C.func i₂)))) =
    ⨅ (w₁ : bSet 𝔹), ⨅ (w₂ : bSet 𝔹), w₁ ∈ᴮ C ⊓ w₂ ∈ᴮ C ⟹ ϕ w₁ w₂ := by
  -- Helper: imp distributes over iInf
  have imp_iInf : ∀ (a : 𝔹) (f : bSet 𝔹 → 𝔹), (a ⟹ ⨅ w, f w) = ⨅ w, a ⟹ f w := by
    intro a f; simp only [imp, sup_iInf_eq]
  -- Step 1: inner bounded_forall (C.func i₁ is fixed)
  simp_rw [fun w₁ => @bounded_forall _ _ C (fun w₂ => ϕ w₁ w₂) (h_congr := fun a b => h₁ w₁ a b)]
  -- LHS = ⨅ i₁, C.bval i₁ ⟹ ⨅ w₂, w₂ ∈ C ⟹ ϕ (C.func i₁) w₂
  -- Step 2: outer bounded_forall
  have h_cong_outer : ∀ (a b : bSet 𝔹), a =ᴮ b ⊓ (⨅ w₂, w₂ ∈ᴮ C ⟹ ϕ a w₂) ≤
      ⨅ w₂, w₂ ∈ᴮ C ⟹ ϕ b w₂ := by
    intro a b; apply le_iInf; intro w₂
    apply le_trans (inf_le_inf_left _ (iInf_le _ w₂))
    rw [← deduction]
    calc (a =ᴮ b ⊓ (w₂ ∈ᴮ C ⟹ ϕ a w₂)) ⊓ w₂ ∈ᴮ C
        ≤ a =ᴮ b ⊓ ((w₂ ∈ᴮ C ⟹ ϕ a w₂) ⊓ w₂ ∈ᴮ C) :=
          le_inf (inf_le_left.trans inf_le_left) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      _ ≤ a =ᴮ b ⊓ ϕ a w₂ := inf_le_inf_left _ bv_imp_elim
      _ ≤ ϕ b w₂ := h₂ w₂ a b
  rw [@bounded_forall _ _ C (fun w₁ => ⨅ w₂, w₂ ∈ᴮ C ⟹ ϕ w₁ w₂) (h_congr := h_cong_outer)]
  -- LHS = ⨅ w₁, w₁ ∈ C ⟹ ⨅ w₂, w₂ ∈ C ⟹ ϕ w₁ w₂
  -- Step 3: distribute imp and curry
  simp_rw [imp_iInf, curry_uncurry]

lemma subset'_inductive (X : bSet 𝔹)
    (H : ⊤ ≤ zorn_chain_hyp X)
    {α : Type u} {S : α → bSet 𝔹} (h_core : core X S) :
    haveI := subset'_partial_order h_core
    ∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c := by
  haveI hPO := subset'_partial_order h_core
  intro C C_chain
  -- Let C' be the bSet indexed by C with func = S ∘ (coe : C → α), bval = ⊤
  -- Abbreviation for C' = bSet_of_core_set h_core C
  -- C'.type = C, C'.func ⟨i, _⟩ = S i, C'.bval _ = ⊤
  set C' := bSet_of_core_set h_core C with hC'_def
  -- Step 1: C' is internally a chain
  have H_internal_chain : (⊤ : 𝔹) ≤
      ⨅ (i₁ : C'.type), (C'.bval i₁ ⟹
      ⨅ (i₂ : C'.type), (C'.bval i₂ ⟹
        (C'.func i₁ ⊆ᴮ C'.func i₂ ⊔ C'.func i₂ ⊆ᴮ C'.func i₁))) := by
    apply le_iInf; intro ⟨i₁, H₁⟩
    rw [show C'.bval ⟨i₁, H₁⟩ = ⊤ from rfl, top_imp]
    apply le_iInf; intro ⟨i₂, H₂⟩
    rw [show C'.bval ⟨i₂, H₂⟩ = ⊤ from rfl, top_imp]
    show (⊤ : 𝔹) ≤ S i₁ ⊆ᴮ S i₂ ⊔ S i₂ ⊆ᴮ S i₁
    -- From C_chain: either i₁ = i₂, or subset' h_core i₁ i₂ or subset' h_core i₂ i₁
    by_cases heq : i₁ = i₂
    · -- i₁ = i₂: S i₁ ⊆ S i₁ = ⊤ (reflexivity)
      subst heq
      apply le_sup_of_le_left
      exact le_of_eq (subset_self_eq_top (x := S i₁)).symm
    · -- i₁ ≠ i₂: use C_chain
      have hchain := C_chain H₁ H₂ heq
      cases hchain with
      | inl h =>
        apply le_sup_of_le_left
        exact le_of_eq (subset'_unfold.mp h).symm
      | inr h =>
        apply le_sup_of_le_right
        exact le_of_eq (subset'_unfold.mp h).symm
  -- Step 2: C' ⊆ X (as a bSet)
  have H_C'_sub_X : (⊤ : 𝔹) ≤ C' ⊆ᴮ X := by
    rw [hC'_def, subset_unfold]
    apply le_iInf; intro ⟨i, hi⟩
    rw [show (bSet_of_core_set h_core C).bval ⟨i, hi⟩ = ⊤ from rfl, top_imp]
    exact top_le_iff.mpr (h_core.1 i)
  -- Step 3: chain condition in the quantified form
  -- We need the chain condition expressed as:
  -- ⊤ ≤ ⨅ w₁ w₂, w₁ ∈ C' ⊓ w₂ ∈ C' ⟹ (w₁ ⊆ w₂ ⊔ w₂ ⊆ w₁)
  -- Use forall_forall_reindex with the internal chain form
  have H_chain_quant : (⊤ : 𝔹) ≤ ⨅ (w₁ : bSet 𝔹), ⨅ (w₂ : bSet 𝔹),
      w₁ ∈ᴮ C' ⊓ w₂ ∈ᴮ C' ⟹ (w₁ ⊆ᴮ w₂ ⊔ w₂ ⊆ᴮ w₁) := by
    rw [← forall_forall_reindex (fun x y => x ⊆ᴮ y ⊔ y ⊆ᴮ x)
        (h₁ := fun x => B_ext_subset_or_subset_right x)
        (h₂ := fun y => B_ext_subset_or_subset_left y)]
    exact H_internal_chain
  -- Step 4: bv_union C' ∈ X
  have H_internal_ub_mem : (⊤ : 𝔹) ≤ bv_union C' ∈ᴮ X := by
    apply bv_context_apply (le_trans H (iInf_le _ C'))
    exact le_inf H_C'_sub_X H_chain_quant
  -- Step 5: bv_union C' is an upper bound on each element of C'
  have H_internal_ub_spec : ∀ i_w : C,
      (⊤ : 𝔹) ≤ S i_w.val ⊆ᴮ bv_union C' := by
    intro ⟨i_w, H_i_w⟩
    -- S i_w = C'.func ⟨i_w, H_i_w⟩ ∈ C', so it ⊆ bv_union C'
    have hmem : (⊤ : 𝔹) ≤ C'.func ⟨i_w, H_i_w⟩ ∈ᴮ C' :=
      le_trans (le_of_eq (of_core_bval (i := ⟨i_w, H_i_w⟩)).symm)
               (mem_mk' C' ⟨i_w, H_i_w⟩)
    -- Use bv_union_spec'' C' : ⊤ ≤ ⨅ x, x ∈ C' ⟹ x ⊆ bv_union C'
    have hspec : (⊤ : 𝔹) ≤ C'.func ⟨i_w, H_i_w⟩ ∈ᴮ C' ⟹ C'.func ⟨i_w, H_i_w⟩ ⊆ᴮ bv_union C' :=
      (bv_union_spec'' C').trans (iInf_le _ (C'.func ⟨i_w, H_i_w⟩))
    exact le_trans (le_inf hspec hmem) bv_imp_elim
  -- Step 6: get w with bv_union C' =ᴮ S w = ⊤
  have H_ub_mem : bv_union C' ∈ᴮ X = ⊤ := top_unique H_internal_ub_mem
  obtain ⟨w, H_w⟩ := core_witness h_core (bv_union C') H_ub_mem
  -- w is the upper bound
  refine ⟨w, fun x_w' H_x_w' => ?_⟩
  -- Need: subset' h_core x_w' w, i.e., S x_w' ⊆ S w = ⊤
  -- Under hPO, the goal is x_w' ≤ w (i.e., subset' h_core x_w' w)
  show subset' h_core x_w' w
  rw [subset'_unfold]
  apply top_unique
  -- S x_w' ⊆ bv_union C' (from H_internal_ub_spec)
  have h_ub_spec : (⊤ : 𝔹) ≤ S x_w' ⊆ᴮ bv_union C' :=
    H_internal_ub_spec ⟨x_w', H_x_w'⟩
  -- And bv_union C' =ᴮ S w = ⊤, so S x_w' ⊆ S w by subst_congr_subset_right
  calc (⊤ : 𝔹) ≤ S x_w' ⊆ᴮ bv_union C' ⊓ bv_union C' =ᴮ S w :=
          le_inf h_ub_spec (le_of_eq H_w.symm)
    _ ≤ S x_w' ⊆ᴮ S w := subst_congr_subset_right

/-- ∀ x, x ≠ ∅ ∧ ((∀ y, y ⊆ x ∧ ∀ w₁ w₂ ∈ y, w₁ ⊆ w₂ ∨ w₂ ⊆ w₁) → (⋃y) ∈ x)
    → ∃ c ∈ x, ∀ z ∈ x, c ⊆ z → c = z -/
-- src/bvm.lean:2447
theorem bSet_zorns_lemma (X : bSet 𝔹) (H_nonempty : (X =ᴮ ∅)ᶜ = ⊤)
    (H : ⊤ ≤ zorn_chain_hyp X) :
    ⊤ ≤ ⨆ c, c ∈ᴮ X ⊓ ⨅ z, z ∈ᴮ X ⟹ (c ⊆ᴮ z ⟹ c =ᴮ z) := by
  -- Step 1: Get a core for X
  obtain ⟨α, S, h_core⟩ := core.mk X
  -- Step 2: Apply Zorn's lemma to get a maximal element c
  letI hPO := subset'_partial_order h_core
  have H_zorn := @zorn_le α hPO.toPreorder (subset'_inductive X H h_core)
  obtain ⟨c, H_c⟩ := H_zorn
  -- H_c : IsMax c, i.e., ∀ a, c ≤ a → a ≤ c
  -- Step 3: S c is in X
  have H_c_in_X : S c ∈ᴮ X = ⊤ := h_core.1 c
  -- Auxiliary: for any a with S a ∈ X = ⊤, S c ⊆ S a ≤ S a = S c
  -- This uses the maximality of c to show a ≤ c, then eq_iff_subset_subset
  have aux : ∀ (a : α), S a ∈ᴮ X = ⊤ → S c ⊆ᴮ S a ≤ S a =ᴮ S c := by
    intro a H_a
    -- Let p = S c ⊆ S a, define v = two_term_mixture p pᶜ (...) (S a) (S c)
    set p := S c ⊆ᴮ S a with hp_def
    have h_anti : p ⊓ pᶜ = ⊥ := inf_compl_eq_bot
    have h_partition : p ⊔ pᶜ = ⊤ := sup_compl_eq_top
    set v := two_term_mixture p pᶜ h_anti (S a) (S c) with hv_def
    -- claim_1: v ∈ X = ⊤
    have claim_1 : v ∈ᴮ X = ⊤ :=
      two_term_mixture_mem_top X (S a) (S c) p pᶜ h_anti h_partition H_a H_c_in_X
    -- claim_2: ∃ z : α, v =ᴮ S z = ⊤
    obtain ⟨z, H_z⟩ := core_witness h_core v claim_1
    -- claim_3: ⊤ ≤ S c ⊆ v
    have claim_3 : (⊤ : 𝔹) ≤ S c ⊆ᴮ v :=
      two_term_mixture_subset_top (S a) (S c) p pᶜ h_anti h_partition hp_def
    -- claim_4: c ≤ z (i.e., S c ⊆ S z = ⊤)
    have claim_4 : c ≤ z := by
      show subset' h_core c z
      rw [subset'_unfold]
      apply top_unique
      calc (⊤ : 𝔹) ≤ S c ⊆ᴮ v ⊓ v =ᴮ S z :=
              le_inf claim_3 (le_of_eq H_z.symm)
        _ ≤ S c ⊆ᴮ S z := subst_congr_subset_right
    -- claim_5: S c =ᴮ S z = ⊤ (from maximality: z ≤ c and c ≤ z)
    have claim_5 : S c =ᴮ S z = ⊤ := by
      have hz_le_c : z ≤ c := H_c claim_4
      apply top_unique
      rw [eq_iff_subset_subset]
      apply le_inf
      · -- S c ⊆ S z = ⊤: from claim_4
        exact le_of_eq (subset'_unfold.mp claim_4).symm
      · -- S z ⊆ S c = ⊤: from hz_le_c
        exact le_of_eq (subset'_unfold.mp hz_le_c).symm
    -- claim_6: ⊤ ≤ v =ᴮ S c (from H_z and claim_5)
    have hSz_eq_Sc : S z =ᴮ S c = ⊤ := by rw [bv_eq_symm]; exact claim_5
    have claim_6 : (⊤ : 𝔹) ≤ v =ᴮ S c := by
      calc (⊤ : 𝔹) ≤ v =ᴮ S z ⊓ S z =ᴮ S c :=
              le_inf (le_of_eq H_z.symm) (le_of_eq hSz_eq_Sc.symm)
        _ ≤ v =ᴮ S c := bv_eq_trans
    -- Now: p = S c ⊆ S a ≤ S a = S c
    -- mixing gives: p ≤ v =ᴮ S a
    have mixing := mixing_lemma_two_term p pᶜ h_anti (S a) (S c)
    -- p ≤ v =ᴮ S a ≤ S a =ᴮ v ≤ S a =ᴮ S c
    calc p ≤ v =ᴮ S a := mixing.1
      _ = S a =ᴮ v := bv_eq_symm
      _ ≤ S a =ᴮ S c := by
          calc S a =ᴮ v ≤ S a =ᴮ v ⊓ v =ᴮ S c :=
                  le_inf le_rfl (le_top.trans claim_6)
            _ ≤ S a =ᴮ S c := bv_eq_trans
  -- Step 4: provide S c as the witness for the iSup
  apply bv_use (S c)
  rw [H_c_in_X, top_inf_eq]
  -- Step 5: prove ⨅ z, z ∈ X ⟹ (S c ⊆ z ⟹ S c = z)
  apply le_iInf; intro x
  rw [← deduction, top_inf_eq, ← deduction]
  -- Goal: x ∈ X ⊓ S c ⊆ x ≤ S c = x
  -- Use core_aux_lemma3 to get S a with x = S a = x ∈ X
  obtain ⟨y, H₁_y, H₂_y⟩ := core_aux_lemma3 X H_nonempty S h_core x
  obtain ⟨a, -, rfl⟩ := H₁_y  -- y = S a
  -- H₂_y : x = S a = x ∈ X (so x ∈ X ≤ x = S a and x = S a ≤ x ∈ X)
  -- Key: we need x ∈ X ⊓ S c ⊆ x ≤ S c = x
  -- Strategy:
  -- (1) x ∈ X ⊓ S c ⊆ x ≤ (x = S a) ⊓ (S a = S c)
  --     Left: x ∈ X ≤ x = S a (from H₂_y.symm)
  --     Right: S c ⊆ x ⊓ x = S a ≤ S c ⊆ S a (subst_congr_subset_right) ≤ S a = S c (aux)
  -- (2) (x = S a) ⊓ (S a = S c) ≤ x = S c ≤ S c = x
  have H₂_y_le : x ∈ᴮ X ≤ x =ᴮ S a := le_of_eq H₂_y.symm
  have h_Sc_sub_Sa : x ∈ᴮ X ⊓ S c ⊆ᴮ x ≤ S c ⊆ᴮ S a :=
    calc x ∈ᴮ X ⊓ S c ⊆ᴮ x
        ≤ x =ᴮ S a ⊓ S c ⊆ᴮ x :=
            le_inf (inf_le_left.trans H₂_y_le) inf_le_right
      _ ≤ S c ⊆ᴮ S a := by
            rw [inf_comm]; exact subst_congr_subset_right
  have h_Sa_eq_Sc : S c ⊆ᴮ S a ≤ S a =ᴮ S c :=
    aux a (core_mem_of_mem_image h_core ⟨a, Set.mem_univ _, rfl⟩)
  calc x ∈ᴮ X ⊓ S c ⊆ᴮ x
      ≤ x =ᴮ S a ⊓ S a =ᴮ S c := by
          apply le_inf
          · exact inf_le_left.trans H₂_y_le
          · exact h_Sc_sub_Sa.trans h_Sa_eq_Sc
    _ ≤ x =ᴮ S c := bv_eq_trans
    _ = S c =ᴮ x := bv_eq_symm

end zorns_lemma

-- src/bvm.lean:2487
section comprehension
variable (ϕ : bSet 𝔹 → 𝔹) (x : bSet 𝔹) (H_congr : B_ext ϕ)

lemma mem_comprehend_iff : ∀ {z : bSet 𝔹} {Γ : 𝔹}, Γ ≤ z ∈ᴮ comprehend ϕ x ↔
    Γ ≤ ⨆ (i : x.type), x.bval i ⊓ (z =ᴮ x.func i ⊓ (fun i : x.type => ϕ (x.func i)) i) := by
  intros; exact mem_subset.mk_iff₂

include H_congr in
lemma mem_comprehend_iff₂ : ∀ {z : bSet 𝔹} {Γ : 𝔹}, Γ ≤ z ∈ᴮ comprehend ϕ x ↔
    Γ ≤ ⨆ w, w ∈ᴮ x ⊓ (z =ᴮ w ⊓ ϕ w) := by
  intro z Γ
  rw [mem_comprehend_iff]
  -- Use bounded_exists: ⨆ i, x.bval i ⊓ ψ (x.func i) = ⨆ w, w ∈ᴮ x ⊓ ψ w
  -- where ψ w = z =ᴮ w ⊓ ϕ w
  have h_cong : ∀ a b : bSet 𝔹, a =ᴮ b ⊓ (z =ᴮ a ⊓ ϕ a) ≤ z =ᴮ b ⊓ ϕ b := by
    intro a b
    apply le_inf
    · -- a =ᴮ b ⊓ z =ᴮ a ≤ z =ᴮ b (by bv_eq_trans: z =ᴮ a ⊓ a =ᴮ b ≤ z =ᴮ b)
      calc a =ᴮ b ⊓ (z =ᴮ a ⊓ ϕ a)
          ≤ a =ᴮ b ⊓ z =ᴮ a := inf_le_inf_left _ inf_le_left
        _ = z =ᴮ a ⊓ a =ᴮ b := by rw [inf_comm]
        _ ≤ z =ᴮ b := bv_eq_trans
    · exact le_trans (inf_le_inf_left _ inf_le_right) (H_congr a b)
  rw [← @bounded_exists _ _ x (fun w => z =ᴮ w ⊓ ϕ w) (h_congr := h_cong)]

variable {ϕ} {H_congr}

lemma comprehend_subset {Γ : 𝔹} : Γ ≤ comprehend ϕ x ⊆ᴮ x := by
  exact subset.mk_subset

variable (ϕ) (H_congr)

include H_congr in
/-- For any ϕ and x, there is a subset y of x such that ∀ z, z ∈ y ↔ z ∈ x ∧ ϕ z -/
lemma bSet_axiom_of_comprehension {Γ : 𝔹} :
    Γ ≤ ⨆ y, (y ⊆ᴮ x ⊓ ⨅ z, ((z ∈ᴮ y) ⇔ (z ∈ᴮ x ⊓ ϕ z))) := by
  apply bv_use (comprehend ϕ x)
  apply le_inf
  · exact @comprehend_subset 𝔹 _ ϕ x Γ
  · apply le_iInf; intro z
    rw [bv_biimp_iff]
    intro Γ' _
    constructor
    · intro H
      -- Forward: z ∈ comprehend ϕ x → z ∈ x ∧ ϕ z
      -- Use mem_comprehend_iff₂ to get ⨆ w, w ∈ x ⊓ (z =ᴮ w ⊓ ϕ w)
      have hsupr := (mem_comprehend_iff₂ ϕ x H_congr (Γ := Γ')).mp H
      -- hsupr : Γ' ≤ ⨆ w, w ∈ᴮ x ⊓ (z =ᴮ w ⊓ ϕ w)
      apply le_trans (a := Γ') hsupr
      apply iSup_le; intro w
      -- Goal: w ∈ᴮ x ⊓ (z =ᴮ w ⊓ ϕ w) ≤ z ∈ᴮ x ⊓ ϕ z
      have hmem : w ∈ᴮ x ⊓ (z =ᴮ w ⊓ ϕ w) ≤ w ∈ᴮ x := inf_le_left
      have heq : w ∈ᴮ x ⊓ (z =ᴮ w ⊓ ϕ w) ≤ z =ᴮ w := inf_le_right.trans inf_le_left
      have hϕ : w ∈ᴮ x ⊓ (z =ᴮ w ⊓ ϕ w) ≤ ϕ w := inf_le_right.trans inf_le_right
      exact le_inf
        (bv_rw' (H := heq) (h_congr := B_ext_mem_left (y := x)) (H_new := hmem))
        (bv_rw' (H := heq) (h_congr := H_congr) (H_new := hϕ))
    · intro H
      -- Backward: z ∈ x ∧ ϕ z → z ∈ comprehend ϕ x
      -- Use mem_comprehend_iff₂: take w = z
      apply (mem_comprehend_iff₂ ϕ x H_congr (Γ := Γ')).mpr
      apply le_iSup_of_le z
      exact le_inf (H.trans inf_le_left) (le_inf bv_refl (H.trans inf_le_right))

end comprehension

-- src/bvm.lean:2557
def dom : ∀ _ : bSet 𝔹, PSet.{u}
  | ⟨α, A, _⟩ => ⟨α, fun i => dom (A i)⟩

-- src/bvm.lean:2572
lemma dom_check : ∀ {x : PSet.{u}}, dom (check x : bSet 𝔹) = x := by
  intro x
  induction x with
  | mk α A ih => simp [dom, check, ih]

end bSet
end Mod_Flypitch4_Bvm


