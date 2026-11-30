-- Prove2me | Definitions.hex_a5.hex_8c.Def_definable_saturated_flypitch_06
-- name    : definable_saturated_flypitch_06
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:51:19.204322+00:00
-- url     : https://prove2.me/theorems/a58cf82d-a0ed-5805-938a-048c55947d6c
-- title:
--   Definable saturated arithmetic: Flypitch4 Boolean-valued forcing supplement (06)
-- statement:
--   Supplementary Boolean-valued set theory and forcing lemmas from `Flypitch4` (not already present in `Def_CH_Cohen_Library01`–`10`) required for the relative consistency of CH with a parameter-free definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   This bundle extends `Def_CH_Cohen_Library10` with declarations from: Flypitch4.BvmExtras.
--
--   **Formalization Note.** Ported under Apache-2.0 from Jesse Han and Floris van Doorn's Flypitch, Ian Klatzco's Lean 4 port, and Elliot Glazer's `erdos501` (`218d1c1e46f77d4db80e566d1721782e85b94a17`).
-- source:
--   https://github.com/elliotglazer/erdos501/tree/218d1c1e46f77d4db80e566d1721782e85b94a17/Flypitch4

import Definitions.hex_57.hex_c8.Def_CH_Cohen_Library10
import Definitions.hex_90.hex_79.Def_definable_saturated_flypitch_05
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

section Mod_Flypitch4_BvmExtras
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/bvm_extras.lean lines 1-700 — Task 14a -/


open scoped Flypitch
open Lattice

universe u

namespace bSet

section extras
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]

-- src/bvm_extras.lean:24


-- src/bvm_extras.lean:27


-- src/bvm_extras.lean:30


-- src/bvm_extras.lean:33


-- src/bvm_extras.lean:36


-- src/bvm_extras.lean:39


-- src/bvm_extras.lean:42
lemma eq_of_mem_singleton {x y : bSet 𝔹} {c : 𝔹} (h : c ≤ y ∈ᴮ ({x} : bSet 𝔹)) : c ≤ x =ᴮ y :=
  le_trans h eq_of_mem_singleton'

-- src/bvm_extras.lean:45
lemma eq_mem_singleton {x y : bSet 𝔹} {Γ : 𝔹} (h : Γ ≤ y ∈ᴮ ({x} : bSet 𝔹)) : Γ ≤ y =ᴮ x :=
  le_trans (eq_of_mem_singleton h) (le_of_eq bv_eq_symm)

-- src/bvm_extras.lean:48
lemma eq_zero_of_mem_one {x : bSet 𝔹} {Γ : 𝔹} (H_mem : Γ ≤ x ∈ᴮ (1 : bSet 𝔹)) : Γ ≤ x =ᴮ 0 := by
  -- 1 = of_nat 1 = check (PSet.ofNat 1) = check (insert ∅ ∅) = insert1 ∅ ∅ = {0}
  -- (PSet.ofNat 1 = insert (PSet.ofNat 0) (PSet.ofNat 0) = insert ∅ ∅ since ofNat 0 = ∅)
  have h_one_eq : (1 : bSet 𝔹) = ({(0 : bSet 𝔹)} : bSet 𝔹) := by
    show of_nat 1 = bSet.insert1 (of_nat 0) ∅
    show check (PSet.ofNat 1) = bSet.insert1 (check (PSet.ofNat 0)) ∅
    simp only [show PSet.ofNat 1 = PSet.insert (PSet.ofNat 0) (PSet.ofNat 0) from rfl]
    rw [check_insert]
    simp only [show PSet.ofNat 0 = (∅ : PSet) from rfl, check_empty_eq_empty]
  rw [h_one_eq] at H_mem
  exact eq_mem_singleton H_mem

-- src/bvm_extras.lean:56


-- src/bvm_extras.lean:62


-- src/bvm_extras.lean:69


-- src/bvm_extras.lean:78


-- src/bvm_extras.lean:81
def binary_union (x y : bSet 𝔹) : bSet 𝔹 := bv_union ({x, y} : bSet 𝔹)

-- src/bvm_extras.lean:84

-- src/bvm_extras.lean:88


-- src/bvm_extras.lean:90


-- src/bvm_extras.lean:92


-- src/bvm_extras.lean:94
lemma mem_binary_inter_iff {x y z : bSet 𝔹} {Γ} :
    Γ ≤ z ∈ᴮ (x ∩ᴮ y) ↔ (Γ ≤ z ∈ᴮ x ∧ Γ ≤ z ∈ᴮ y) := by
  -- (x ∩ᴮ y).bval i = x.bval i ⊓ (x.func i ∈ᴮ y)
  -- (x ∩ᴮ y).func i = x.func i
  -- z ∈ᴮ (x ∩ᴮ y) = ⨆ i, (x.bval i ⊓ x.func i ∈ᴮ y) ⊓ z =ᴮ x.func i
  constructor
  · intro H
    constructor
    · -- z ∈ᴮ x: strip the x.func i ∈ᴮ y part
      rw [mem_unfold] at H ⊢
      apply le_trans H; apply iSup_le; intro i
      apply le_iSup_of_le i
      simp only [binary_inter_bval, binary_inter_func]
      exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
    · -- z ∈ᴮ y: from x.func i ∈ᴮ y and z =ᴮ x.func i
      -- Use subst_congr_mem_left' with u=x.func i, v=z, w=y
      -- need: Γ_1 ≤ x.func i =ᴮ z and Γ_1 ≤ x.func i ∈ᴮ y
      rw [mem_unfold] at H
      apply le_trans H; apply iSup_le; intro i
      simp only [binary_inter_bval, binary_inter_func]
      -- Γ_1 = (x.bval i ⊓ x.func i ∈ᴮ y) ⊓ z =ᴮ x.func i
      exact subst_congr_mem_left' (bv_symm inf_le_right) (inf_le_left.trans inf_le_right)
  · intro ⟨H₁, H₂⟩
    -- Use H₁ : Γ ≤ z ∈ᴮ x and H₂ : Γ ≤ z ∈ᴮ y
    -- z ∈ᴮ x = ⨆ i, x.bval i ⊓ z =ᴮ x.func i
    -- We need ⨆ i, (x.bval i ⊓ x.func i ∈ᴮ y) ⊓ z =ᴮ x.func i
    -- Augment with H₂: Γ ≤ (⨆ i, x.bval i ⊓ z =ᴮ x.func i) ⊓ z ∈ᴮ y
    -- Then: (x.bval i ⊓ z =ᴮ x.func i) ⊓ z ∈ᴮ y ≤ (x.bval i ⊓ x.func i ∈ᴮ y) ⊓ z =ᴮ x.func i
    rw [mem_unfold] at H₁ ⊢
    calc Γ ≤ (⨆ i : x.type, x.bval i ⊓ z =ᴮ x.func i) ⊓ z ∈ᴮ y := le_inf H₁ H₂
      _ ≤ ⨆ i : x.type, (x.bval i ⊓ z =ᴮ x.func i) ⊓ z ∈ᴮ y := by
              rw [iSup_inf_eq]
      _ ≤ ⨆ i : (x ∩ᴮ y).type, (x ∩ᴮ y).bval i ⊓ z =ᴮ (x ∩ᴮ y).func i := by
              apply iSup_le; intro i; apply le_iSup_of_le i
              simp only [binary_inter_bval, binary_inter_func]
              -- (x.bval i ⊓ z =ᴮ x.func i) ⊓ z ∈ᴮ y ≤ (x.bval i ⊓ x.func i ∈ᴮ y) ⊓ z =ᴮ x.func i
              refine le_inf (le_inf ?_ ?_) ?_
              · exact inf_le_left.trans inf_le_left
              · -- (x.bval i ⊓ z =ᴮ x.func i) ⊓ z ∈ᴮ y ≤ x.func i ∈ᴮ y
                -- Use subst_congr_mem_left: z =ᴮ x.func i ⊓ z ∈ᴮ y ≤ x.func i ∈ᴮ y
                exact le_trans (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
                               subst_congr_mem_left
              · exact inf_le_left.trans inf_le_right

-- src/bvm_extras.lean:112
lemma subset_binary_inter_iff {x y z : bSet 𝔹} {Γ} :
    Γ ≤ z ⊆ᴮ x ∩ᴮ y ↔ (Γ ≤ z ⊆ᴮ x ∧ Γ ≤ z ⊆ᴮ y) := by
  constructor
  · intro H
    constructor
    · -- z ⊆ x: every w ∈ z is in x ∩ y hence in x
      rw [subset_unfold']; apply le_iInf; intro w; rw [← deduction]
      have hmem : Γ ⊓ w ∈ᴮ z ≤ w ∈ᴮ (x ∩ᴮ y) := mem_of_mem_subset (le_trans inf_le_left H) inf_le_right
      exact (mem_binary_inter_iff.mp hmem).1
    · -- z ⊆ y: every w ∈ z is in x ∩ y hence in y
      rw [subset_unfold']; apply le_iInf; intro w; rw [← deduction]
      have hmem : Γ ⊓ w ∈ᴮ z ≤ w ∈ᴮ (x ∩ᴮ y) := mem_of_mem_subset (le_trans inf_le_left H) inf_le_right
      exact (mem_binary_inter_iff.mp hmem).2
  · intro ⟨H₁, H₂⟩
    rw [subset_unfold']; apply le_iInf; intro w; rw [← deduction]
    apply mem_binary_inter_iff.mpr
    exact ⟨mem_of_mem_subset (le_trans inf_le_left H₁) inf_le_right, mem_of_mem_subset (le_trans inf_le_left H₂) inf_le_right⟩

-- src/bvm_extras.lean:126


-- src/bvm_extras.lean:132


-- src/bvm_extras.lean:139


-- src/bvm_extras.lean:146
lemma binary_inter_subset_left {x y : bSet 𝔹} {Γ} : Γ ≤ x ∩ᴮ y ⊆ᴮ x := by
  rw [subset_unfold']; apply le_iInf; intro z; rw [← deduction]
  have h : Γ ⊓ z ∈ᴮ (x ∩ᴮ y) ≤ z ∈ᴮ x ∧ Γ ⊓ z ∈ᴮ (x ∩ᴮ y) ≤ z ∈ᴮ y :=
    mem_binary_inter_iff.mp inf_le_right
  exact h.1

-- src/bvm_extras.lean:150
lemma binary_inter_subset_right {x y : bSet 𝔹} {Γ} : Γ ≤ x ∩ᴮ y ⊆ᴮ y := by
  rw [subset_unfold']; apply le_iInf; intro z; rw [← deduction]
  have h : Γ ⊓ z ∈ᴮ (x ∩ᴮ y) ≤ z ∈ᴮ x ∧ Γ ⊓ z ∈ᴮ (x ∩ᴮ y) ≤ z ∈ᴮ y :=
    mem_binary_inter_iff.mp inf_le_right
  exact h.2

-- src/bvm_extras.lean:158


-- src/bvm_extras.lean:166


-- src/bvm_extras.lean:179


-- src/bvm_extras.lean:182


-- src/bvm_extras.lean:185


-- src/bvm_extras.lean:204


-- src/bvm_extras.lean:207


-- src/bvm_extras.lean:209


-- src/bvm_extras.lean:216


-- src/bvm_extras.lean:219


-- src/bvm_extras.lean:222


-- src/bvm_extras.lean:225


-- src/bvm_extras.lean:240


-- src/bvm_extras.lean:243


-- src/bvm_extras.lean:246


-- src/bvm_extras.lean:257


-- src/bvm_extras.lean:260


-- src/bvm_extras.lean:263


-- src/bvm_extras.lean:265


-- src/bvm_extras.lean:270


-- src/bvm_extras.lean:273


-- src/bvm_extras.lean:276


-- src/bvm_extras.lean:287


-- src/bvm_extras.lean:297


-- src/bvm_extras.lean:316


-- src/bvm_extras.lean:330


-- src/bvm_extras.lean:333


-- src/bvm_extras.lean:342


-- src/bvm_extras.lean:345


-- src/bvm_extras.lean:349


-- src/bvm_extras.lean:353


-- src/bvm_extras.lean:355


-- src/bvm_extras.lean:357


-- src/bvm_extras.lean:360


-- src/bvm_extras.lean:362


-- src/bvm_extras.lean:366


-- src/bvm_extras.lean:371


-- src/bvm_extras.lean:389


-- src/bvm_extras.lean:392


-- src/bvm_extras.lean:400


-- src/bvm_extras.lean:408


-- src/bvm_extras.lean:411


-- src/bvm_extras.lean:415


-- src/bvm_extras.lean:428


-- src/bvm_extras.lean:441


-- src/bvm_extras.lean:448


-- src/bvm_extras.lean:465


-- src/bvm_extras.lean:489


-- src/bvm_extras.lean:494


-- src/bvm_extras.lean:499


-- src/bvm_extras.lean:506
-- (In Lean 4 port, PSet.pair is PSet.pSet_pair from PSetOrdinal.lean)
lemma check_pset_pair {x y : PSet.{u}} {Γ} :
    Γ ≤ check (PSet.pSet_pair x y) =ᴮ pair (check x) (check y : bSet 𝔹) := by
  have h : check (PSet.pSet_pair x y) = pair (check x) (check y : bSet 𝔹) := by
    show check (PSet.insert (PSet.insert x ∅) (PSet.insert (PSet.insert x (PSet.insert y ∅)) ∅)) =
      bSet.insert1 (bSet.insert1 (check x) ∅)
        (bSet.insert1 (bSet.insert1 (check x) (bSet.insert1 (check y) ∅)) ∅)
    rw [check_insert, check_insert, check_insert, check_insert]
    simp [check_empty_eq_empty]
  rw [h]; exact bv_refl

-- Auxiliary: propositional equality check (pSet_pair a b) = pair (check a) (check b)
private lemma check_pset_pair_eq {x y : PSet.{u}} :
    (check (PSet.pSet_pair x y) : bSet 𝔹) = pair (check x) (check y) := by
  show check (PSet.insert (PSet.insert x ∅) (PSet.insert (PSet.insert x (PSet.insert y ∅)) ∅)) =
    bSet.insert1 (bSet.insert1 (check x) ∅)
      (bSet.insert1 (bSet.insert1 (check x) (bSet.insert1 (check y) ∅)) ∅)
  rw [check_insert, check_insert, check_insert, check_insert]
  simp [check_empty_eq_empty]

-- src/bvm_extras.lean:514
-- (In Lean 4 port, PSet.prod is PSet.pSet_prod from PSetOrdinal.lean)
lemma check_pset_prod {x y : PSet.{u}} {Γ : 𝔹} :
    Γ ≤ check (PSet.pSet_prod x y) =ᴮ prod (check x) (check y) := by
  cases x with | mk xα xA =>
  cases y with | mk yα yA =>
  -- After cases: check (pSet_prod ...) = bSet.mk (xα × yα) (fun ij => check (pSet_pair (xA ij.1) (yA ij.2))) (fun _ => ⊤)
  -- prod (check ...) (check ...) = bSet.mk (xα × yα) (fun ij => pair (check (xA ij.1)) (check (yA ij.2))) (fun ij => ⊤ ⊓ ⊤)
  -- They are equal since check (pSet_pair a b) = pair (check a) (check b) and ⊤ ⊓ ⊤ = ⊤
  have h : (check (PSet.pSet_prod (PSet.mk xα xA) (PSet.mk yα yA)) : bSet 𝔹) =
      prod (check (PSet.mk xα xA)) (check (PSet.mk yα yA)) := by
    simp only [PSet.pSet_prod, check, prod]
    congr 1
    · funext ij
      exact check_pset_pair_eq
    · funext ij
      simp [top_inf_eq]
  rw [h]; exact bv_refl

-- src/bvm_extras.lean:535


-- src/bvm_extras.lean:538


-- src/bvm_extras.lean:548


-- src/bvm_extras.lean:551


-- src/bvm_extras.lean:561


-- src/bvm_extras.lean:565


-- src/bvm_extras.lean:568
lemma is_total_iff_is_total' {Γ : 𝔹} {x y f} :
    Γ ≤ is_total x y f ↔ Γ ≤ is_total' x y f := by
  -- Prove is_total = is_total' at the value level, then rewrite
  -- bounded_forall converts ⨅ i, x.bval i ⟹ ψ (x.func i) ↔ ⨅ w, w ∈ x ⟹ ψ w
  -- bounded_exists converts ⨆ j, y.bval j ⊓ ϕ (y.func j) ↔ ⨆ w, w ∈ y ⊓ ϕ w
  -- Prove is_total = is_total' using bounded_forall and bounded_exists
  suffices h : is_total x y f = is_total' x y f by rw [h]
  simp only [is_total, is_total']
  -- Step 1: expand inner ⨆ on LHS via bounded_exists
  have inner_eq : ∀ w₁ : bSet 𝔹, (⨆ w₂ : bSet 𝔹, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f) =
      (⨆ j : y.type, y.bval j ⊓ pair w₁ (y.func j) ∈ᴮ f) :=
    fun w₁ => (@bounded_exists 𝔹 _ y (fun w₂ => pair w₁ w₂ ∈ᴮ f)
      (h_congr := B_ext_pair_mem_right)).symm
  -- Step 2: expand outer ⨅ via bounded_forall
  rw [show (⨅ w₁ : bSet 𝔹, w₁ ∈ᴮ x ⟹ ⨆ w₂ : bSet 𝔹, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f) =
       (⨅ i : x.type, x.bval i ⟹ ⨆ w₂ : bSet 𝔹, w₂ ∈ᴮ y ⊓ pair (x.func i) w₂ ∈ᴮ f) from
    (@bounded_forall 𝔹 _ x (fun w₁ => ⨆ w₂ : bSet 𝔹, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f)
      (h_congr := fun w₁ w₂ =>
        B_ext_iSup (h := fun w₂ => B_ext_inf B_ext_const B_ext_pair_mem_left) w₁ w₂)).symm]
  congr 1; ext i
  congr 1
  exact inner_eq (x.func i)

-- src/bvm_extras.lean:581

-- src/bvm_extras.lean:588


-- src/bvm_extras.lean:591


-- src/bvm_extras.lean:595
lemma is_func'_empty {Γ : 𝔹} {x} : Γ ≤ is_func' (∅ : bSet 𝔹) x ∅ := by
  apply le_inf
  · apply le_iInf; intro w₁; apply le_iInf; intro w₂; apply le_iInf; intro v₁; apply le_iInf; intro v₂
    rw [← deduction]
    -- pair w₁ v₁ ∈ ∅ ⊓ pair w₂ v₂ ∈ ∅ ≤ ⊥
    exact le_trans (bot_of_mem_empty (inf_le_right.trans inf_le_left)) bot_le
  · exact forall_empty

-- src/bvm_extras.lean:604
-- aka function extensionality


-- src/bvm_extras.lean:610
-- aka function extensionality


-- src/bvm_extras.lean:614


-- src/bvm_extras.lean:622
-- bounded image


-- src/bvm_extras.lean:625


-- src/bvm_extras.lean:628


-- src/bvm_extras.lean:638

-- src/bvm_extras.lean:649


-- src/bvm_extras.lean:658


-- src/bvm_extras.lean:668
-- bounded preimage


-- src/bvm_extras.lean:671


-- src/bvm_extras.lean:673

-- src/bvm_extras.lean:687


-- src/bvm_extras.lean:690


-- src/bvm_extras.lean:692
lemma is_func'_of_is_function {Γ : 𝔹} {x y f} (H_func : Γ ≤ is_function x y f) :
    Γ ≤ is_func' x y f := le_trans H_func inf_le_left

-- src/bvm_extras.lean:694
lemma eq_of_is_function_of_eq {a b x y f x' y' : bSet 𝔹} {Γ : 𝔹}
    (H_is_function : Γ ≤ is_function a b f) (H_eq₁ : Γ ≤ x =ᴮ y)
    (H_mem₁ : Γ ≤ pair x x' ∈ᴮ f) (H_mem₂ : Γ ≤ pair y y' ∈ᴮ f) : Γ ≤ x' =ᴮ y' :=
  eq_of_is_func'_of_eq (is_func'_of_is_function H_is_function) H_eq₁ H_mem₁ H_mem₂

-- src/bvm_extras.lean:697
lemma subset_prod_of_is_function {Γ : 𝔹} {x y f} (H_func : Γ ≤ is_function x y f) :
    Γ ≤ f ⊆ᴮ prod x y := le_trans H_func inf_le_right

-- src/bvm_extras.lean:699
lemma is_total_of_is_function {x y f : bSet 𝔹} {Γ} (H_func : Γ ≤ is_function x y f) :
    Γ ≤ is_total x y f :=
  is_total_of_is_func' (is_func'_of_is_function H_func)

-- ============================================================
-- Task 14b: src/bvm_extras.lean lines 700-1300
-- ============================================================

-- src/bvm_extras.lean:702
lemma mem_domain_of_is_function {x y f : bSet 𝔹} {Γ} {z w : bSet 𝔹}
    (H_mem : Γ ≤ pair z w ∈ᴮ f) (H_func : Γ ≤ is_function x y f) : Γ ≤ z ∈ᴮ x :=
  (mem_prod_iff.mp (mem_of_mem_subset (subset_prod_of_is_function H_func) H_mem)).left

-- src/bvm_extras.lean:709
lemma mem_codomain_of_is_function {x y f : bSet 𝔹} {Γ} {z w : bSet 𝔹}
    (H_mem : Γ ≤ pair z w ∈ᴮ f) (H_func : Γ ≤ is_function x y f) : Γ ≤ w ∈ᴮ y :=
  (mem_prod_iff.mp (mem_of_mem_subset (subset_prod_of_is_function H_func) H_mem)).right

-- src/bvm_extras.lean:716
lemma factor_image_is_func' {x y f : bSet 𝔹} {Γ} (H_is_func' : Γ ≤ is_func' x y f) :
    Γ ≤ is_func' x (image x y f) f := by
  refine le_inf (le_trans H_is_func' inf_le_left) ?_
  apply le_iInf; intro w₁; rw [← deduction]
  -- Goal: Γ ⊓ w₁ ∈ᴮ x ≤ ⨆ w₂, w₂ ∈ᴮ image x y f ⊓ pair w₁ w₂ ∈ᴮ f
  have H_total := is_total_of_is_func' H_is_func'
  have H_Γ : Γ ⊓ w₁ ∈ᴮ x ≤ Γ := inf_le_left
  have H_w₁ : Γ ⊓ w₁ ∈ᴮ x ≤ w₁ ∈ᴮ x := inf_le_right
  have H_total_spec := le_trans H_Γ (le_trans H_total (iInf_le _ w₁))
  -- H_total_spec : Γ ⊓ w₁ ∈ᴮ x ≤ w₁ ∈ᴮ x ⟹ ⨆ w₂, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f
  have H_step := le_trans (le_inf H_total_spec H_w₁) bv_imp_elim
  -- H_step : Γ ⊓ w₁ ∈ᴮ x ≤ ⨆ w₂, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f
  -- upgrade w₂ ∈ y to w₂ ∈ image x y f using mem_image
  calc Γ ⊓ w₁ ∈ᴮ x
      ≤ (⨆ w₂, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f) ⊓ (Γ ⊓ w₁ ∈ᴮ x) := le_inf H_step le_rfl
    _ ≤ ⨆ w₂, (w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f) ⊓ (Γ ⊓ w₁ ∈ᴮ x) := (iSup_inf_eq _ _).le
    _ ≤ ⨆ w₂, w₂ ∈ᴮ image x y f ⊓ pair w₁ w₂ ∈ᴮ f := by
          apply iSup_le; intro w₂; apply le_iSup_of_le w₂
          -- Context: (w₂ ∈ y ⊓ pair w₁ w₂ ∈ f) ⊓ (Γ ⊓ w₁ ∈ x)
          refine le_inf ?_ (inf_le_left.trans inf_le_right)
          exact mem_image (inf_le_left.trans inf_le_right)
            (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_left)

-- src/bvm_extras.lean:727
lemma factor_image_is_function {x y f : bSet 𝔹} {Γ} (H_is_function : Γ ≤ is_function x y f) :
    Γ ≤ is_function x (image x y f) f := by
  refine le_inf ?_ ?_
  · exact factor_image_is_func' (is_func'_of_is_function H_is_function)
  · rw [subset_unfold']; apply le_iInf; intro w; rw [← deduction]
    -- Goal: Γ ⊓ w ∈ f ≤ w ∈ prod x (image x y f)
    -- Step 1: w ∈ f → w ∈ prod x y
    have H_sub := subset_prod_of_is_function H_is_function
    have H_w_prod_xy : Γ ⊓ w ∈ᴮ f ≤ w ∈ᴮ prod x y :=
      mem_of_mem_subset (le_trans inf_le_left H_sub) inf_le_right
    -- Step 2: Augment with context to extract prod x y index
    -- H_w_prod_xy : Γ ⊓ w ∈ f ≤ w ∈ prod x y
    -- Unfold prod membership in the calc chain
    have H_w_prod_unfold : Γ ⊓ w ∈ᴮ f ≤ ⨆ p : x.type × y.type,
        (x.bval p.1 ⊓ y.bval p.2) ⊓ w =ᴮ pair (x.func p.1) (y.func p.2) := by
      calc Γ ⊓ w ∈ᴮ f ≤ w ∈ᴮ prod x y := H_w_prod_xy
        _ = ⨆ p : x.type × y.type, (prod x y).bval p ⊓ w =ᴮ (prod x y).func p := mem_unfold
        _ = ⨆ p : x.type × y.type, (x.bval p.1 ⊓ y.bval p.2) ⊓ w =ᴮ pair (x.func p.1) (y.func p.2) :=
              rfl
    calc Γ ⊓ w ∈ᴮ f
        ≤ (⨆ p : x.type × y.type, (x.bval p.1 ⊓ y.bval p.2) ⊓ w =ᴮ pair (x.func p.1) (y.func p.2)) ⊓
            (Γ ⊓ w ∈ᴮ f) := le_inf H_w_prod_unfold le_rfl
      _ ≤ ⨆ p : x.type × y.type, ((x.bval p.1 ⊓ y.bval p.2) ⊓ w =ᴮ pair (x.func p.1) (y.func p.2)) ⊓
              (Γ ⊓ w ∈ᴮ f) := (iSup_inf_eq _ _).le
      _ ≤ w ∈ᴮ prod x (image x y f) := by
            apply iSup_le; intro ⟨i, j⟩
            -- Context: ((x.bval i ⊓ y.bval j) ⊓ w =ᴮ pair (x.func i) (y.func j)) ⊓ (Γ ⊓ w ∈ f)
            -- Abbrev and extract components
            set L := (x.bval i ⊓ y.bval j) ⊓ w =ᴮ pair (x.func i) (y.func j)
            set R := Γ ⊓ w ∈ᴮ f
            -- hxb : L ⊓ R ≤ x.bval i
            have hxb : L ⊓ R ≤ x.bval i :=
              (inf_le_left (b := R)).trans ((inf_le_left (b := w =ᴮ pair (x.func i) (y.func j))).trans inf_le_left)
            have hyb : L ⊓ R ≤ y.bval j :=
              (inf_le_left (b := R)).trans ((inf_le_left (b := w =ᴮ pair (x.func i) (y.func j))).trans inf_le_right)
            have heq : L ⊓ R ≤ w =ᴮ pair (x.func i) (y.func j) :=
              (inf_le_left (b := R)).trans inf_le_right
            have hw_f : L ⊓ R ≤ w ∈ᴮ f :=
              (inf_le_right (a := L)).trans inf_le_right
            have hpair_f := subst_congr_mem_left' heq hw_f
            have hxi := le_trans hxb (mem_mk' x i)
            have hyj := le_trans hyb (mem_mk' y j)
            have himage := mem_image hpair_f hxi hyj
            exact subst_congr_mem_left' (bv_symm heq) (prod_mem hxi himage)

-- src/bvm_extras.lean:740
lemma check_is_total {x y f : PSet.{u}} (H_total : PSet.is_total x y f) {Γ : 𝔹} :
    Γ ≤ is_total (check x) (check y) (check f) := by
  cases y with | mk yα yA =>
  cases x with | mk xα xA =>
  -- After cases: check_cast, check_cast_symm are id (types are definitionally equal)
  rw [is_total_iff_is_total']
  apply le_iInf; intro i
  simp only [check_bval_top, top_imp]
  -- Goal: Γ ≤ ⨆ j, (check (PSet.mk yα yA)).bval j ⊓
  --            pair ((check (PSet.mk xα xA)).func i) ((check (PSet.mk yα yA)).func j) ∈ᴮ check f
  -- .func and .bval are definitional from `check = bSet.mk ...`
  -- (check (PSet.mk xα xA)).func i = check (xA i) definitionally
  -- (check (PSet.mk yα yA)).bval j = ⊤ definitionally
  -- (check (PSet.mk yα yA)).func j = check (yA j) definitionally
  obtain ⟨w, Hw_mem, Hw_pair⟩ := H_total (xA i) (PSet.func_mem (PSet.mk xα xA) i)
  obtain ⟨j₀, Hj₀⟩ := Hw_mem
  apply le_iSup_of_le j₀
  simp only [check_bval_top, top_inf_eq]
  -- Goal: Γ ≤ pair (check (xA i)) (check (yA j₀)) ∈ᴮ check f
  -- pSet_pair (xA i) (yA j₀) ∈ f
  have Hpair : PSet.pSet_pair (xA i) (yA j₀) ∈ f :=
    (PSet.pSet_pair_mem_congr_right Hj₀).mp Hw_pair
  exact subst_congr_mem_left' check_pset_pair (check_mem Hpair)

-- src/bvm_extras.lean:757
-- Helper: membership in check f as iSup over indices
private lemma check_mem_as_iSup {f : PSet.{u}} {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]
    {z : bSet 𝔹} : z ∈ᴮ (check f : bSet 𝔹) = ⨆ k : f.Type, z =ᴮ check (f.Func k) := by
  cases f with | mk α A =>
  simp only [mem_unfold, check, bSet.bval, bSet.func, top_inf_eq, PSet.mk_func]
  rfl

lemma check_is_func {x y f : PSet.{u}} (H_func : PSet.is_func x y f) {Γ : 𝔹} :
    Γ ≤ is_function (check x) (check y) (check f) := by
  -- is_function = is_func' ⊓ (check f ⊆ prod (check x) (check y))
  refine le_inf (le_inf ?_ (check_is_total (PSet.is_total_of_is_func H_func))) ?_
  · -- Goal: Γ ≤ is_func (check f)
    apply le_iInf; intro w₁; apply le_iInf; intro w₂
    apply le_iInf; intro v₁; apply le_iInf; intro v₂
    rw [← deduction, ← deduction]
    -- For each pair of indices k₁, k₂, prove the branch
    -- For each pair of indices, prove the branch using PSet.is_func
    suffices key : ∀ k₁ k₂ : f.Type,
        Γ ⊓ (pair w₁ v₁ =ᴮ check (f.Func k₁) ⊓ pair w₂ v₂ =ᴮ check (f.Func k₂)) ⊓ w₁ =ᴮ w₂ ≤ v₁ =ᴮ v₂ by
      -- Γ₀ ≤ ⨆ k₁ k₂, Γ_kk via iSup distribution
      -- Rewrite pair wᵢ vᵢ ∈ check f as ⨆ k, A k, then distribute ⊓ over ⨆
      rw [show pair w₁ v₁ ∈ᴮ (check f : bSet 𝔹) = ⨆ k₁ : f.Type, pair w₁ v₁ =ᴮ check (f.Func k₁)
          from check_mem_as_iSup,
          show pair w₂ v₂ ∈ᴮ (check f : bSet 𝔹) = ⨆ k₂ : f.Type, pair w₂ v₂ =ᴮ check (f.Func k₂)
          from check_mem_as_iSup]
      -- Now goal: Γ ⊓ ((⨆ k₁, A k₁) ⊓ (⨆ k₂, B k₂)) ⊓ C ≤ P
      -- Use simp to distribute completely, then iSup_le
      simp only [iSup_inf_eq', inf_iSup_eq', inf_assoc]
      apply iSup_le; intro k₁
      apply iSup_le; intro k₂
      -- After simp, k₁/k₂ may be swapped relative to key's expectation
      -- Try key k₂ k₁ with re-association
      have h := key k₂ k₁; simp only [inf_assoc] at h; exact h
    intro k₁ k₂
    set Γ_kk := Γ ⊓ (pair w₁ v₁ =ᴮ check (f.Func k₁) ⊓ pair w₂ v₂ =ᴮ check (f.Func k₂)) ⊓ w₁ =ᴮ w₂
    by_cases h_pos : ⊥ < Γ_kk
    · obtain ⟨ij₁, hij₁⟩ := PSet.subset_prod_of_is_func H_func k₁
      obtain ⟨ij₂, hij₂⟩ := PSet.subset_prod_of_is_func H_func k₂
      simp only [PSet.pSet_prod, PSet.mk_func] at hij₁ hij₂
      have hfk₁_bveq : Γ_kk ≤ check (f.Func k₁) =ᴮ pair (check (x.Func ij₁.1)) (check (y.Func ij₁.2)) := by
        have h : (⊤ : 𝔹) ≤ check (f.Func k₁) =ᴮ check (PSet.pSet_pair (x.Func ij₁.1) (y.Func ij₁.2)) :=
          check_bv_eq hij₁
        rw [check_pset_pair_eq] at h; exact le_trans le_top h
      have hfk₂_bveq : Γ_kk ≤ check (f.Func k₂) =ᴮ pair (check (x.Func ij₂.1)) (check (y.Func ij₂.2)) := by
        have h : (⊤ : 𝔹) ≤ check (f.Func k₂) =ᴮ check (PSet.pSet_pair (x.Func ij₂.1) (y.Func ij₂.2)) :=
          check_bv_eq hij₂
        rw [check_pset_pair_eq] at h; exact le_trans le_top h
      have hpair₁ : Γ_kk ≤ pair w₁ v₁ =ᴮ pair (check (x.Func ij₁.1)) (check (y.Func ij₁.2)) :=
        bv_trans (inf_le_left.trans (inf_le_right.trans inf_le_left)) hfk₁_bveq
      have hpair₂ : Γ_kk ≤ pair w₂ v₂ =ᴮ pair (check (x.Func ij₂.1)) (check (y.Func ij₂.2)) :=
        bv_trans (inf_le_left.trans (inf_le_right.trans inf_le_right)) hfk₂_bveq
      have hw_eq : Γ_kk ≤ w₁ =ᴮ w₂ := inf_le_right
      have hw₁ : Γ_kk ≤ w₁ =ᴮ check (x.Func ij₁.1) := (pair_eq_pair_iff.mp hpair₁).1
      have hv₁ : Γ_kk ≤ v₁ =ᴮ check (y.Func ij₁.2) := (pair_eq_pair_iff.mp hpair₁).2
      have hw₂ : Γ_kk ≤ w₂ =ᴮ check (x.Func ij₂.1) := (pair_eq_pair_iff.mp hpair₂).1
      have hv₂ : Γ_kk ≤ v₂ =ᴮ check (y.Func ij₂.2) := (pair_eq_pair_iff.mp hpair₂).2
      have hx_bveq : Γ_kk ≤ check (x.Func ij₁.1) =ᴮ check (x.Func ij₂.1) :=
        bv_trans (bv_symm hw₁) (bv_trans hw_eq hw₂)
      have hEquiv_x : PSet.Equiv (x.Func ij₁.1) (x.Func ij₂.1) :=
        check_eq_reflect h_pos hx_bveq
      have hmemf₁ : PSet.pSet_pair (x.Func ij₁.1) (y.Func ij₁.2) ∈ f :=
        PSet.mem_iff.mpr ⟨k₁, hij₁.symm⟩
      have hmemf₂ : PSet.pSet_pair (x.Func ij₂.1) (y.Func ij₂.2) ∈ f :=
        PSet.mem_iff.mpr ⟨k₂, hij₂.symm⟩
      have hEquiv_y : PSet.Equiv (y.Func ij₁.2) (y.Func ij₂.2) :=
        PSet.eq_of_is_func_of_eq H_func hmemf₁ hmemf₂ hEquiv_x
      have hy_bveq : Γ_kk ≤ check (y.Func ij₁.2) =ᴮ check (y.Func ij₂.2) :=
        le_trans le_top (check_eq hEquiv_y)
      exact bv_trans hv₁ (bv_trans hy_bveq (bv_symm hv₂))
    · rw [bot_lt_iff_not_le_bot, not_not] at h_pos
      exact le_trans h_pos bot_le
  · -- Goal: Γ ≤ check f ⊆ prod (check x) (check y)
    -- Use subst_congr_subset_right : a ⊆ b ⊓ b =ᴮ c ≤ a ⊆ c
    have h_sub : Γ ≤ check f ⊆ᴮ check (PSet.pSet_prod x y) :=
      check_subset (PSet.subset_prod_of_is_func H_func)
    exact le_trans (le_inf h_sub check_pset_prod) subst_congr_subset_right

-- src/bvm_extras.lean:797
def function_of_func' {x y f : bSet 𝔹} {Γ} (_H_is_func' : Γ ≤ is_func' x y f) : bSet 𝔹 :=
  f ∩ᴮ (prod x y)

-- src/bvm_extras.lean:800


-- src/bvm_extras.lean:804


-- src/bvm_extras.lean:807


-- src/bvm_extras.lean:810


-- src/bvm_extras.lean:812
lemma is_inj_of_is_injective_function {x y f : bSet 𝔹} {Γ : 𝔹} :
    Γ ≤ is_injective_function x y f → Γ ≤ is_inj f :=
  fun h => le_trans h inf_le_right

-- src/bvm_extras.lean:814
lemma factor_image_is_injective_function {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_is_function : Γ ≤ is_injective_function x y f) :
    Γ ≤ is_injective_function x (image x y f) f :=
  le_inf (factor_image_is_function (le_trans H_is_function inf_le_left))
         (le_trans H_is_function inf_le_right)

-- src/bvm_extras.lean:821


-- src/bvm_extras.lean:824
lemma is_func'_of_is_injective_function {x y f : bSet 𝔹} {Γ}
    (H : Γ ≤ is_injective_function x y f) : Γ ≤ is_func' x y f :=
  is_func'_of_is_function (le_trans H inf_le_left)

-- src/bvm_extras.lean:828
lemma check_is_injective_function {x y f : PSet.{u}}
    (H_inj : PSet.is_injective_function x y f) {Γ : 𝔹} :
    Γ ≤ bSet.is_injective_function (check x) (check y) (check f) := by
  refine le_inf (check_is_func H_inj.1) ?_
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction]
  suffices key : ∀ k₁ k₂ : f.Type,
      Γ ⊓ (pair w₁ v₁ =ᴮ check (f.Func k₁) ⊓ (pair w₂ v₂ =ᴮ check (f.Func k₂) ⊓ v₁ =ᴮ v₂)) ≤ w₁ =ᴮ w₂ by
    -- Goal: Γ ⊓ (pair w₁ v₁ ∈ check f ⊓ pair w₂ v₂ ∈ check f ⊓ v₁ =ᴮ v₂) ≤ w₁ =ᴮ w₂
    -- Rewrite membership as iSup, distribute
    rw [show pair w₁ v₁ ∈ᴮ (check f : bSet 𝔹) = ⨆ k₁ : f.Type, pair w₁ v₁ =ᴮ check (f.Func k₁)
        from check_mem_as_iSup,
        show pair w₂ v₂ ∈ᴮ (check f : bSet 𝔹) = ⨆ k₂ : f.Type, pair w₂ v₂ =ᴮ check (f.Func k₂)
        from check_mem_as_iSup]
    simp only [iSup_inf_eq', inf_iSup_eq', inf_assoc]
    apply iSup_le; intro k₁
    apply iSup_le; intro k₂
    have h := key k₂ k₁; (try simp only [inf_assoc] at h); exact h
  intro k₁ k₂
  set Γ_kk := Γ ⊓ (pair w₁ v₁ =ᴮ check (f.Func k₁) ⊓ (pair w₂ v₂ =ᴮ check (f.Func k₂) ⊓ v₁ =ᴮ v₂))
  by_cases h_pos : ⊥ < Γ_kk
  · obtain ⟨ij₁, hij₁⟩ := PSet.subset_prod_of_is_func H_inj.1 k₁
    obtain ⟨ij₂, hij₂⟩ := PSet.subset_prod_of_is_func H_inj.1 k₂
    simp only [PSet.pSet_prod, PSet.mk_func] at hij₁ hij₂
    have hfk₁_bveq : Γ_kk ≤ check (f.Func k₁) =ᴮ pair (check (x.Func ij₁.1)) (check (y.Func ij₁.2)) := by
      have h : (⊤ : 𝔹) ≤ check (f.Func k₁) =ᴮ check (PSet.pSet_pair (x.Func ij₁.1) (y.Func ij₁.2)) :=
        check_bv_eq hij₁
      rw [check_pset_pair_eq] at h; exact le_trans le_top h
    have hfk₂_bveq : Γ_kk ≤ check (f.Func k₂) =ᴮ pair (check (x.Func ij₂.1)) (check (y.Func ij₂.2)) := by
      have h : (⊤ : 𝔹) ≤ check (f.Func k₂) =ᴮ check (PSet.pSet_pair (x.Func ij₂.1) (y.Func ij₂.2)) :=
        check_bv_eq hij₂
      rw [check_pset_pair_eq] at h; exact le_trans le_top h
    have hpair₁ : Γ_kk ≤ pair w₁ v₁ =ᴮ pair (check (x.Func ij₁.1)) (check (y.Func ij₁.2)) :=
      bv_trans (inf_le_right.trans inf_le_left) hfk₁_bveq
    have hpair₂ : Γ_kk ≤ pair w₂ v₂ =ᴮ pair (check (x.Func ij₂.1)) (check (y.Func ij₂.2)) :=
      bv_trans (inf_le_right.trans (inf_le_right.trans inf_le_left)) hfk₂_bveq
    have hv_eq : Γ_kk ≤ v₁ =ᴮ v₂ := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hw₁ : Γ_kk ≤ w₁ =ᴮ check (x.Func ij₁.1) := (pair_eq_pair_iff.mp hpair₁).1
    have hv₁ : Γ_kk ≤ v₁ =ᴮ check (y.Func ij₁.2) := (pair_eq_pair_iff.mp hpair₁).2
    have hw₂ : Γ_kk ≤ w₂ =ᴮ check (x.Func ij₂.1) := (pair_eq_pair_iff.mp hpair₂).1
    have hv₂ : Γ_kk ≤ v₂ =ᴮ check (y.Func ij₂.2) := (pair_eq_pair_iff.mp hpair₂).2
    have hy_bveq : Γ_kk ≤ check (y.Func ij₁.2) =ᴮ check (y.Func ij₂.2) :=
      bv_trans (bv_symm hv₁) (bv_trans hv_eq hv₂)
    have hEquiv_y : PSet.Equiv (y.Func ij₁.2) (y.Func ij₂.2) :=
      check_eq_reflect h_pos hy_bveq
    have hmemf₁ : PSet.pSet_pair (x.Func ij₁.1) (y.Func ij₁.2) ∈ f :=
      PSet.mem_iff.mpr ⟨k₁, hij₁.symm⟩
    have hmemf₂ : PSet.pSet_pair (x.Func ij₂.1) (y.Func ij₂.2) ∈ f :=
      PSet.mem_iff.mpr ⟨k₂, hij₂.symm⟩
    have hEquiv_x : PSet.Equiv (x.Func ij₁.1) (x.Func ij₂.1) :=
      H_inj.2 (x.Func ij₁.1) (x.Func ij₂.1) (y.Func ij₁.2) (y.Func ij₂.2)
        ⟨hmemf₁, hmemf₂, hEquiv_y⟩
    have hx_bveq : Γ_kk ≤ check (x.Func ij₁.1) =ᴮ check (x.Func ij₂.1) :=
      le_trans le_top (check_eq hEquiv_x)
    exact bv_trans hw₁ (bv_trans hx_bveq (bv_symm hw₂))
  · rw [bot_lt_iff_not_le_bot, not_not] at h_pos
    exact le_trans h_pos bot_le

-- src/bvm_extras.lean:868


-- src/bvm_extras.lean:879
-- not really funext since it doesn't use extensionality in an essential way


-- src/bvm_extras.lean:891

-- src/bvm_extras.lean:897
lemma is_surj_empty {Γ : 𝔹} : Γ ≤ is_surj (∅ : bSet 𝔹) ∅ ∅ :=
  forall_empty

-- src/bvm_extras.lean:900
lemma function_of_func'_is_function {x y f : bSet 𝔹} {Γ} (H_is_func' : Γ ≤ is_func' x y f) :
    Γ ≤ is_function x y (function_of_func' H_is_func') := by
  refine le_inf (le_inf ?_ ?_) ?_
  · exact is_func_subset_of_is_func (is_func_of_is_func' H_is_func') binary_inter_subset_left
  · -- totality: for every w₁ ∈ x, ∃ w₂ ∈ y, pair w₁ w₂ ∈ f ∩ prod x y
    apply le_iInf; intro w₁; rw [← deduction, inf_comm]
    -- let Γ_1 := w₁ ∈ᴮ x ⊓ Γ
    have H_total : Γ ≤ is_total x y f := is_total_of_is_func' H_is_func'
    -- Goal: w₁ ∈ x ⊓ Γ ≤ ⨆ w₂, w₂ ∈ y ⊓ pair w₁ w₂ ∈ (f ∩ prod x y)
    -- From H_total: Γ ≤ is_total x y f
    have H_total_spec : w₁ ∈ᴮ x ⊓ Γ ≤ w₁ ∈ᴮ x ⟹ ⨆ w₂, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f :=
      le_trans (le_trans inf_le_right H_total) (iInf_le _ w₁)
    -- H_total_spec : w₁ ∈ x ⊓ Γ ≤ w₁ ∈ x ⟹ ⨆ w₂, w₂ ∈ y ⊓ pair w₁ w₂ ∈ f
    have step : w₁ ∈ᴮ x ⊓ Γ ≤ ⨆ w₂, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f :=
      le_trans (le_inf H_total_spec (inf_le_left (b := Γ))) bv_imp_elim
    -- Augment step with the context to include w₁ ∈ x
    calc w₁ ∈ᴮ x ⊓ Γ
        ≤ (⨆ w₂, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f) ⊓ (w₁ ∈ᴮ x ⊓ Γ) := le_inf step le_rfl
      _ ≤ ⨆ w₂, (w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ f) ⊓ (w₁ ∈ᴮ x ⊓ Γ) := (iSup_inf_eq _ _).le
      _ ≤ ⨆ w₂, w₂ ∈ᴮ y ⊓ pair w₁ w₂ ∈ᴮ (f ∩ᴮ prod x y) := by
            apply iSup_le; intro w₂; apply le_iSup_of_le w₂
            refine le_inf (inf_le_left.trans inf_le_left) ?_
            -- need: (w₂ ∈ y ⊓ pair w₁ w₂ ∈ f) ⊓ (w₁ ∈ x ⊓ Γ) ≤ pair w₁ w₂ ∈ (f ∩ prod x y)
            apply mem_binary_inter_iff.mpr
            constructor
            · exact inf_le_left.trans inf_le_right
            · exact le_trans (le_inf (inf_le_right.trans inf_le_left)
                (inf_le_left.trans inf_le_left)) prod_mem_old
  · exact binary_inter_subset_right

-- src/bvm_extras.lean:913
lemma function_of_func'_surj_of_surj {x y f : bSet 𝔹} {Γ}
    (H_is_func' : Γ ≤ is_func' x y f) (H_is_surj : Γ ≤ is_surj x y f) :
    Γ ≤ is_surj x y (function_of_func' H_is_func') := by
  apply le_iInf; intro z; rw [← deduction]
  -- Goal: Γ ⊓ z ∈ᴮ y ≤ ⨆ w, w ∈ᴮ x ⊓ pair w z ∈ᴮ (f ∩ᴮ prod x y)
  have step : Γ ⊓ z ∈ᴮ y ≤ ⨆ w, w ∈ᴮ x ⊓ pair w z ∈ᴮ f :=
    le_trans (le_inf (le_trans (le_trans inf_le_left H_is_surj) (iInf_le _ z)) inf_le_right) bv_imp_elim
  calc Γ ⊓ z ∈ᴮ y
      ≤ (⨆ w, w ∈ᴮ x ⊓ pair w z ∈ᴮ f) ⊓ (Γ ⊓ z ∈ᴮ y) := le_inf step le_rfl
    _ ≤ ⨆ w, (w ∈ᴮ x ⊓ pair w z ∈ᴮ f) ⊓ (Γ ⊓ z ∈ᴮ y) := (iSup_inf_eq _ _).le
    _ ≤ ⨆ w, w ∈ᴮ x ⊓ pair w z ∈ᴮ (f ∩ᴮ prod x y) := by
          apply iSup_le; intro w; apply le_iSup_of_le w
          refine le_inf (inf_le_left.trans inf_le_left) ?_
          apply mem_binary_inter_iff.mpr
          exact ⟨inf_le_left.trans inf_le_right,
            le_trans (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
              prod_mem_old⟩

-- src/bvm_extras.lean:921
lemma function_of_func'_inj_of_inj {x y f : bSet 𝔹} {Γ} {H : Γ ≤ is_func' x y f}
    (H_is_inj : Γ ≤ is_inj f) : Γ ≤ is_inj (function_of_func' H) := by
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction]
  -- Goal: Γ ⊓ (pair w₁ v₁ ∈ᴮ (f ∩ᴮ prod x y) ⊓ pair w₂ v₂ ∈ᴮ (f ∩ᴮ prod x y) ⊓ v₁ =ᴮ v₂) ≤ w₁ =ᴮ w₂
  -- use binary_inter_subset_left to extract pair wᵢ vᵢ ∈ f
  -- Abbreviate the context
  set Γ₁ := Γ ⊓ (pair w₁ v₁ ∈ᴮ (f ∩ᴮ prod x y) ⊓ pair w₂ v₂ ∈ᴮ (f ∩ᴮ prod x y) ⊓ v₁ =ᴮ v₂)
  have hmem₁ : Γ₁ ≤ pair w₁ v₁ ∈ᴮ f :=
    mem_of_mem_subset binary_inter_subset_left (inf_le_right.trans (inf_le_left.trans inf_le_left))
  have hmem₂ : Γ₁ ≤ pair w₂ v₂ ∈ᴮ f :=
    mem_of_mem_subset binary_inter_subset_left (inf_le_right.trans (inf_le_left.trans inf_le_right))
  have hveq : Γ₁ ≤ v₁ =ᴮ v₂ := inf_le_right.trans inf_le_right
  have hspec : Γ₁ ≤ pair w₁ v₁ ∈ᴮ f ⊓ pair w₂ v₂ ∈ᴮ f ⊓ v₁ =ᴮ v₂ ⟹ w₁ =ᴮ w₂ :=
    le_trans inf_le_left (le_trans H_is_inj
      ((iInf_le _ w₁).trans (iInf_le _ w₂) |>.trans (iInf_le _ v₁) |>.trans (iInf_le _ v₂)))
  exact le_trans (le_inf hspec (le_inf (le_inf hmem₁ hmem₂) hveq)) bv_imp_elim

-- src/bvm_extras.lean:931
lemma surj_image {x y f : bSet 𝔹} {Γ} (H_func : Γ ≤ is_func' x y f) :
    Γ ≤ is_surj x (image x y f) f := by
  apply le_iInf; intro w; rw [← deduction]
  -- After rw [← deduction], goal is: Γ ⊓ w ∈ᴮ image x y f ≤ ⨆ u, u ∈ᴮ x ⊓ pair u w ∈ᴮ f
  have hmem : Γ ⊓ w ∈ᴮ image x y f ≤ w ∈ᴮ image x y f := inf_le_right
  rw [mem_image_iff] at hmem
  exact hmem.right

-- src/bvm_extras.lean:938
lemma image_eq_codomain_of_surj {x y f : bSet 𝔹} {Γ}
    (H_surj : Γ ≤ is_surj x y f) : Γ ≤ image x y f =ᴮ y := by
  refine subset_ext image_subset ?_
  rw [subset_unfold']; apply le_iInf; intro z; rw [← deduction]
  -- After rw [← deduction], goal is: Γ ⊓ z ∈ᴮ y ≤ z ∈ᴮ image x y f
  have hΓ : Γ ⊓ z ∈ᴮ y ≤ Γ := inf_le_left
  have hmem : Γ ⊓ z ∈ᴮ y ≤ z ∈ᴮ y := inf_le_right
  have hspec := le_trans hΓ (le_trans H_surj (iInf_le _ z))
  -- hspec : Γ ⊓ z ∈ᴮ y ≤ z ∈ᴮ y ⟹ ⨆ w, w ∈ᴮ x ⊓ pair w z ∈ᴮ f
  rw [mem_image_iff]
  exact ⟨hmem, le_trans (le_inf hspec hmem) bv_imp_elim⟩

-- src/bvm_extras.lean:946


-- src/bvm_extras.lean:950


-- src/bvm_extras.lean:952
def injection_into (x y : bSet 𝔹) : 𝔹 := ⨆ f, is_injective_function x y f

-- src/bvm_extras.lean:954
lemma injection_into_of_injects_into {x y : bSet 𝔹} {Γ} (H : Γ ≤ injects_into x y) :
    Γ ≤ injection_into x y :=
  -- injects_into x y = ⨆ f, (is_func' x y f) ⊓ is_inj f
  -- injection_into x y = ⨆ f, is_injective_function x y f
  H.trans (iSup_le fun f =>
    le_iSup_of_le (function_of_func' inf_le_left)
      (le_inf (function_of_func'_is_function inf_le_left)
        (function_of_func'_inj_of_inj inf_le_right)))

-- src/bvm_extras.lean:963
lemma injects_into_of_injection_into {x y : bSet 𝔹} {Γ} (H_inj : Γ ≤ injection_into x y) :
    Γ ≤ injects_into x y :=
  -- injection_into x y = ⨆ f, is_injective_function x y f = ⨆ f, is_function x y f ⊓ is_inj f
  -- injects_into x y = ⨆ f, (is_func' x y f) ⊓ is_inj f
  -- is_function x y f = is_func' x y f ⊓ ..., so is_function ≤ is_func'
  H_inj.trans (iSup_le fun f =>
    le_iSup_of_le f (le_inf (inf_le_left.trans inf_le_left) inf_le_right))

-- src/bvm_extras.lean:969
lemma injects_into_iff_injection_into {x y : bSet 𝔹} {Γ} :
    Γ ≤ injects_into x y ↔ Γ ≤ injection_into x y :=
  ⟨injection_into_of_injects_into, injects_into_of_injection_into⟩

-- src/bvm_extras.lean:972
lemma check_injects_into {x y : PSet.{u}} (H_inj : PSet.injects_into x y) {Γ : 𝔹} :
    Γ ≤ bSet.injects_into (check x) (check y) := by
  -- injects_into = ∃ f, is_injective_function x y f
  -- bSet.injects_into = ⨆ f, is_func' f ⊓ is_inj f
  obtain ⟨f, hf_inj⟩ := H_inj
  apply le_iSup_of_le (check f)
  refine le_inf ?_ ?_
  · exact is_func'_of_is_function (check_is_func hf_inj.1)
  · exact le_trans (check_is_injective_function hf_inj) inf_le_right

-- src/bvm_extras.lean:981


-- src/bvm_extras.lean:983


-- src/bvm_extras.lean:985
-- larger_than y z = ⨆ S f, S ⊆ y ⊓ is_func' S z f ⊓ is_surj S z f
-- B_ext as function of z:
-- is_total S z f = ⨅ w₁, w₁ ∈ S ⟹ ⨆ w₂, w₂ ∈ z ⊓ pair w₁ w₂ ∈ f
-- is_surj S z f = ⨅ v, v ∈ z ⟹ ⨆ w, w ∈ S ⊓ pair w v ∈ f

-- src/bvm_extras.lean:988
-- larger_than z y = ⨆ S f, S ⊆ z ⊓ is_func' S y f ⊓ is_surj S y f
-- B_ext as function of z: S ⊆ z = ⨅ j, S.bval j ⟹ S.func j ∈ z


-- src/bvm_extras.lean:991
-- injects_into z y = ⨆ f, is_func' z y f ⊓ is_inj f
-- is_func' z y f = is_func f ⊓ is_total z y f
-- is_total z y f = ⨅ w₁, w₁ ∈ z ⟹ ⨆ w₂, w₂ ∈ y ⊓ pair w₁ w₂ ∈ f
-- B_ext as function of z: w₁ ∈ z changes with z


-- src/bvm_extras.lean:994
-- injects_into y z = ⨆ f, is_func' y z f ⊓ is_inj f
-- B_ext as function of z (in codomain y→z)


-- ============================================================
-- src/bvm_extras.lean lines 1004-1300
-- ============================================================

-- src/bvm_extras.lean:1018
-- The pointed_extension construction: extends a partial surjection f : S ↠ y
-- to a total surjection x ↠ y by mapping elements outside S to b.
-- This definition uses subset.mk over (prod x y).type, with bval encoding
-- the condition.


-- src/bvm_extras.lean:1023


-- src/bvm_extras.lean:1072-1215: All lemmas about pointed_extension
-- These are sorry-stubbed since they require heavy tactic work.

-- src/bvm_extras.lean:1136
lemma pointed_extension_is_func {x y : bSet 𝔹} {Γ : 𝔹} {S f b : bSet 𝔹}
    (H_b : Γ ≤ b ∈ᴮ y) (H_S : Γ ≤ S ⊆ᴮ x)
    (H_surj : Γ ≤ is_func' S y f ⊓ is_surj S y f) :
    Γ ≤ is_func (pointed_extension b H_b H_S H_surj) := by
  -- pe = subset.mk φ over prod x y
  set pe := pointed_extension b H_b H_S H_surj
  set φ : (prod x y).type → 𝔹 := fun pr =>
    (x.func pr.1 ∈ᴮ S ⟹ pair (x.func pr.1) (y.func pr.2) ∈ᴮ f) ⊓
    ((x.func pr.1 ∈ᴮ S)ᶜ ⟹ y.func pr.2 =ᴮ b)
  have hpe_eq : pe = subset.mk φ := rfl
  have hmem_pe : ∀ (w v : bSet 𝔹), pair w v ∈ᴮ pe ≤
      ⨆ pr : (prod x y).type, pair w v =ᴮ (prod x y).func pr ⊓ (φ pr ⊓ (prod x y).bval pr) :=
    fun w v => hpe_eq ▸ mem_subset.mk_iff.mp le_rfl
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction, ← deduction]
  -- Carry context through first membership iSup
  apply (le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans (hmem_pe w₁ v₁)))) le_rfl).trans
  apply (iSup_inf_eq _ _).le.trans; apply iSup_le; intro pr₁; obtain ⟨i, j⟩ := pr₁
  simp only [prod_func, prod_bval, φ]
  -- Carry context through second membership iSup
  apply (le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (hmem_pe w₂ v₂))))) le_rfl).trans
  apply (iSup_inf_eq _ _).le.trans
  apply iSup_le; intro pr₂; obtain ⟨i', j'⟩ := pr₂
  simp only [prod_func, prod_bval, φ]
  -- Name the current context explicitly to enable type inference
  set ctx2 := (pair w₂ v₂ =ᴮ pair (x.func i') (y.func j') ⊓
      (((x.func i' ∈ᴮ S ⟹ pair (x.func i') (y.func j') ∈ᴮ f) ⊓ ((x.func i' ∈ᴮ S)ᶜ ⟹ y.func j' =ᴮ b)) ⊓
        (x.bval i' ⊓ y.bval j'))) ⊓
    ((pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓
        (((x.func i ∈ᴮ S ⟹ pair (x.func i) (y.func j) ∈ᴮ f) ⊓ ((x.func i ∈ᴮ S)ᶜ ⟹ y.func j =ᴮ b)) ⊓
          (x.bval i ⊓ y.bval j))) ⊓
      (Γ ⊓ (pair w₁ v₁ ∈ᴮ pe ⊓ pair w₂ v₂ ∈ᴮ pe) ⊓ w₁ =ᴮ w₂))
  -- Extract components:
  -- pr₁chunk accessible via inf_le_right.trans inf_le_left
  -- pr₂chunk accessible via inf_le_left
  have hw1xi : ctx2 ≤ w₁ =ᴮ x.func i :=
    inf_le_right.trans (inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_left))
  have hv1yj : ctx2 ≤ v₁ =ᴮ y.func j :=
    inf_le_right.trans (inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_right))
  have hw2xi' : ctx2 ≤ w₂ =ᴮ x.func i' :=
    inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_left)
  have hv2yj' : ctx2 ≤ v₂ =ᴮ y.func j' :=
    inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_right)
  have hw12 : ctx2 ≤ w₁ =ᴮ w₂ := inf_le_right.trans (inf_le_right.trans inf_le_right)
  have hφij : ctx2 ≤ (x.func i ∈ᴮ S ⟹ pair (x.func i) (y.func j) ∈ᴮ f) ⊓
      ((x.func i ∈ᴮ S)ᶜ ⟹ y.func j =ᴮ b) :=
    inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))
  have hφi'j' : ctx2 ≤ (x.func i' ∈ᴮ S ⟹ pair (x.func i') (y.func j') ∈ᴮ f) ⊓
      ((x.func i' ∈ᴮ S)ᶜ ⟹ y.func j' =ᴮ b) :=
    inf_le_left.trans (inf_le_right.trans inf_le_left)
  -- x.func i =ᴮ x.func i' via w₁=xi, w₁=w₂, w₂=xi'
  have hxi_xi' : ctx2 ≤ x.func i =ᴮ x.func i' :=
    le_trans (le_inf (bv_symm hw1xi) (le_trans (le_inf hw12 hw2xi') bv_eq_trans)) bv_eq_trans
  -- Case split on x.func i ∈ S
  have h_em_i : ctx2 ≤ x.func i ∈ᴮ S ⊔ (x.func i ∈ᴮ S)ᶜ := le_top.trans (by rw [sup_compl_eq_top])
  apply le_trans (le_inf le_rfl h_em_i)
  apply bv_or_elim_right
  · -- Subcase: ctx2 ⊓ x.func i ∈ S ≤ v₁ =ᴮ v₂
    have hmem_S : ctx2 ⊓ x.func i ∈ᴮ S ≤ x.func i ∈ᴮ S := inf_le_right
    have hpair1_f : _ ≤ pair (x.func i) (y.func j) ∈ᴮ f :=
      le_trans (le_inf (inf_le_left.trans (hφij.trans inf_le_left)) hmem_S) bv_imp_elim
    have hmem_S' : _ ≤ x.func i' ∈ᴮ S :=
      bv_rw' (H := bv_symm (inf_le_left.trans hxi_xi')) (h_congr := B_ext_mem_left)
        (H_new := hmem_S)
    have hpair2_f : _ ≤ pair (x.func i') (y.func j') ∈ᴮ f :=
      le_trans (le_inf (inf_le_left.trans (hφi'j'.trans inf_le_left)) hmem_S') bv_imp_elim
    -- is_func f from H_surj: go ctx2 → ctx2 → Γ → is_func' S y f → is_func f
    have his_func : ctx2 ⊓ x.func i ∈ᴮ S ≤ is_func f :=
      is_func_of_is_func' (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans
        (inf_le_left.trans (inf_le_left.trans (H_surj.trans inf_le_left))))))
    have hyfunc_eq : ctx2 ⊓ x.func i ∈ᴮ S ≤ y.func j =ᴮ y.func j' :=
      eq_of_is_func_of_eq his_func (inf_le_left.trans hxi_xi') hpair1_f hpair2_f
    -- v₁ =ᴮ v₂: chain v₁ =ᴮ yj =ᴮ yj' =ᴮ v₂
    exact le_trans (le_inf (le_trans (le_inf (inf_le_left.trans hv1yj) hyfunc_eq) bv_eq_trans)
          (bv_symm (inf_le_left.trans hv2yj')))
        bv_eq_trans
  · -- Subcase: ctx2 ⊓ (x.func i ∈ S)ᶜ ≤ v₁ =ᴮ v₂
    have hnot_S : ctx2 ⊓ (x.func i ∈ᴮ S)ᶜ ≤ (x.func i ∈ᴮ S)ᶜ := inf_le_right
    have hyj_b : _ ≤ y.func j =ᴮ b :=
      le_trans (le_inf (inf_le_left.trans (hφij.trans inf_le_right)) hnot_S) bv_imp_elim
    -- rewrite xi =ᴮ xi' to get xi' ∉ S from xi ∉ S
    have hnot_S' : _ ≤ (x.func i' ∈ᴮ S)ᶜ :=
      bv_rw' (H := bv_symm (inf_le_left.trans hxi_xi'))
        (h_congr := B_ext_neg (h := B_ext_mem_left (y := S))) (H_new := hnot_S)
    have hyj'_b : _ ≤ y.func j' =ᴮ b :=
      le_trans (le_inf (inf_le_left.trans (hφi'j'.trans inf_le_right)) hnot_S') bv_imp_elim
    -- v₁ =ᴮ v₂: chain v₁ =ᴮ yj =ᴮ b =ᴮ yj' =ᴮ v₂ (via bv_symm)
    exact le_trans (le_inf
          (le_trans (le_inf (inf_le_left.trans hv1yj) hyj_b) bv_eq_trans)
          (le_trans (le_inf (bv_symm hyj'_b) (bv_symm (inf_le_left.trans hv2yj'))) bv_eq_trans))
        bv_eq_trans

-- src/bvm_extras.lean:1177
lemma pointed_extension_is_total {x y : bSet 𝔹} {Γ : 𝔹} {S f b : bSet 𝔹}
    (H_b : Γ ≤ b ∈ᴮ y) (H_S : Γ ≤ S ⊆ᴮ x)
    (H_surj : Γ ≤ is_func' S y f ⊓ is_surj S y f) :
    Γ ≤ is_total x y (pointed_extension b H_b H_S H_surj) := by
  set pe := pointed_extension b H_b H_S H_surj
  set φ : (prod x y).type → 𝔹 := fun pr =>
    (x.func pr.1 ∈ᴮ S ⟹ pair (x.func pr.1) (y.func pr.2) ∈ᴮ f) ⊓
    ((x.func pr.1 ∈ᴮ S)ᶜ ⟹ y.func pr.2 =ᴮ b)
  -- Helper: pair (x.func i) (y.func j) ∈ pe given the bval conditions
  have hmem_pe_of_bval : ∀ (i : x.type) (j : y.type),
      ∀ {Δ : 𝔹}, Δ ≤ x.bval i → Δ ≤ y.bval j → Δ ≤ φ (i, j) →
      Δ ≤ pair (x.func i) (y.func j) ∈ᴮ pe := by
    intro i j Δ hxi hyj hφ
    show Δ ≤ pair (x.func i) (y.func j) ∈ᴮ subset.mk φ
    rw [mem_subset.mk_iff]
    apply le_iSup_of_le (i, j)
    simp only [prod_func, prod_bval]
    exact le_inf bv_refl (le_inf hφ (le_inf hxi hyj))
  -- is_total x y pe = ⨅ w₁, w₁ ∈ x ⟹ ⨆ w₂, w₂ ∈ y ⊓ pair w₁ w₂ ∈ pe
  -- Use is_total' form to work with indices directly
  rw [is_total_iff_is_total']
  apply le_iInf; intro i; rw [← deduction]
  -- ctx₀ = Γ ⊓ x.bval i; case split on x.func i ∈ S
  -- Case split on x.func i ∈ S
  have h_split_i : Γ ⊓ x.bval i ≤ (Γ ⊓ x.bval i) ⊓ x.func i ∈ᴮ S ⊔
      (Γ ⊓ x.bval i) ⊓ (x.func i ∈ᴮ S)ᶜ := by
    rw [← inf_sup_left]; simp [sup_compl_eq_top]
  apply le_trans h_split_i; apply bv_or_elim
  · -- Case (Γ ⊓ x.bval i) ⊓ x.func i ∈ S: get v₂ from is_total S y f
    set ctx_iS := (Γ ⊓ x.bval i) ⊓ x.func i ∈ᴮ S
    have hxi_bval : ctx_iS ≤ x.bval i := inf_le_left.trans inf_le_right
    have hxi_mem_S : ctx_iS ≤ x.func i ∈ᴮ S := inf_le_right
    have htotal_S : ctx_iS ≤ is_total S y f :=
      is_total_of_is_func' (inf_le_left.trans (inf_le_left.trans (H_surj.trans inf_le_left)))
    have hget_v : _ ≤ ⨆ v₂, v₂ ∈ᴮ y ⊓ pair (x.func i) v₂ ∈ᴮ f :=
      le_trans (le_inf (le_trans htotal_S (iInf_le _ (x.func i))) hxi_mem_S) bv_imp_elim
    -- Carry through v₂ and get index j from v₂ ∈ y via bounded_exists
    apply le_trans (le_inf hget_v le_rfl); rw [iSup_inf_eq']; apply iSup_le; intro v₂
    -- v₂ ∈ y = ⨆ j, y.bval j ⊓ v₂ =ᴮ y.func j
    -- Context: (v₂ ∈ y ⊓ pair xi v₂ ∈ f) ⊓ ctx_iS
    have hv2_mem_y : (v₂ ∈ᴮ y ⊓ pair (x.func i) v₂ ∈ᴮ f) ⊓ ctx_iS ≤ v₂ ∈ᴮ y :=
      inf_le_left.trans inf_le_left
    apply le_trans (le_inf (hv2_mem_y.trans (le_of_eq mem_unfold)) le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro j
    -- ctx_j: set explicit name for inference
    set ctx_j := (y.bval j ⊓ v₂ =ᴮ y.func j) ⊓ ((v₂ ∈ᴮ y ⊓ pair (x.func i) v₂ ∈ᴮ f) ⊓ ctx_iS)
    have hyj_bval : ctx_j ≤ y.bval j := inf_le_left.trans inf_le_left
    have hv2_yj : ctx_j ≤ v₂ =ᴮ y.func j := inf_le_left.trans inf_le_right
    have hpair_f : ctx_j ≤ pair (x.func i) (y.func j) ∈ᴮ f :=
      bv_rw' (H := bv_symm hv2_yj) (h_congr := B_ext_pair_mem_right)
        (H_new := inf_le_right.trans (inf_le_left.trans inf_le_right))
    -- Provide y.func j (index j) as witness for is_total'
    apply le_iSup_of_le j; refine le_inf hyj_bval ?_
    show ctx_j ≤ pair (x.func i) (y.func j) ∈ᴮ subset.mk φ
    rw [mem_subset.mk_iff]; apply le_iSup_of_le (i, j); simp only [prod_func, prod_bval]
    refine le_inf bv_refl (le_inf ?_
      (le_inf (inf_le_right.trans (inf_le_right.trans hxi_bval)) hyj_bval))
    -- φ (i, j) = (xi ∈ S ⟹ pair xi yj ∈ f) ⊓ ((xi ∈ S)ᶜ ⟹ yj = b)
    exact le_inf
      (bv_imp_intro_lemma (le_trans inf_le_left hpair_f))
      (bv_imp_intro_lemma (bv_exfalso (le_trans
        (le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
          inf_le_right)
        (le_of_eq inf_compl_eq_bot))))
  · -- Case ctx₀ ⊓ (x.func i ∈ S)ᶜ: use b ∈ y
    set ctx_notS := (Γ ⊓ x.bval i) ⊓ (x.func i ∈ᴮ S)ᶜ
    have hxi_bval : ctx_notS ≤ x.bval i := inf_le_left.trans inf_le_right
    have hnot_S : ctx_notS ≤ (x.func i ∈ᴮ S)ᶜ := inf_le_right
    have hb_mem_y : ctx_notS ≤ b ∈ᴮ y := inf_le_left.trans (inf_le_left.trans H_b)
    -- Get j from b ∈ y
    apply le_trans (le_inf (hb_mem_y.trans (le_of_eq mem_unfold)) le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro j
    set ctx_jn := (y.bval j ⊓ b =ᴮ y.func j) ⊓ ctx_notS
    have hyj_bval : ctx_jn ≤ y.bval j := inf_le_left.trans inf_le_left
    have hb_yj : ctx_jn ≤ b =ᴮ y.func j := inf_le_left.trans inf_le_right
    -- Provide y.func j (index j) as witness for is_total'
    apply le_iSup_of_le j; refine le_inf hyj_bval ?_
    show ctx_jn ≤ pair (x.func i) (y.func j) ∈ᴮ subset.mk φ
    rw [mem_subset.mk_iff]; apply le_iSup_of_le (i, j); simp only [prod_func, prod_bval]
    refine le_inf bv_refl (le_inf ?_ (le_inf (inf_le_right.trans hxi_bval) hyj_bval))
    -- φ (i, j)
    exact le_inf
      (bv_imp_intro_lemma (bv_exfalso (le_trans
        (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_right)))
        (le_of_eq inf_compl_eq_bot))))
      (bv_imp_intro_lemma (bv_symm (inf_le_left.trans hb_yj)))

-- src/bvm_extras.lean:1191
lemma pointed_extension_is_func' {x y : bSet 𝔹} {Γ : 𝔹} {S f b : bSet 𝔹}
    (H_b : Γ ≤ b ∈ᴮ y) (H_S : Γ ≤ S ⊆ᴮ x)
    (H_surj : Γ ≤ is_func' S y f ⊓ is_surj S y f) :
    Γ ≤ is_func' x y (pointed_extension b H_b H_S H_surj) :=
  le_inf (pointed_extension_is_func H_b H_S H_surj)
         (pointed_extension_is_total H_b H_S H_surj)

-- src/bvm_extras.lean:1198
lemma pointed_extension_is_surj {x y : bSet 𝔹} {Γ : 𝔹} {S f b : bSet 𝔹}
    (H_b : Γ ≤ b ∈ᴮ y) (H_S : Γ ≤ S ⊆ᴮ x)
    (H_surj : Γ ≤ is_func' S y f ⊓ is_surj S y f) :
    Γ ≤ is_surj x y (pointed_extension b H_b H_S H_surj) := by
  set pe := pointed_extension b H_b H_S H_surj
  set φ : (prod x y).type → 𝔹 := fun pr =>
    (x.func pr.1 ∈ᴮ S ⟹ pair (x.func pr.1) (y.func pr.2) ∈ᴮ f) ⊓
    ((x.func pr.1 ∈ᴮ S)ᶜ ⟹ y.func pr.2 =ᴮ b)
  -- is_surj x y pe = ⨅ v, v ∈ y ⟹ ⨆ w, w ∈ x ⊓ pair w v ∈ pe
  apply le_iInf; intro v; rw [← deduction]
  -- ctx₀ = Γ ⊓ v ∈ y
  -- Step 1: use is_surj S y f to get w ∈ S ⊓ pair w v ∈ f
  have hfunc'_Sf : Γ ⊓ v ∈ᴮ y ≤ is_func' S y f :=
    inf_le_left.trans (H_surj.trans inf_le_left)
  have hsurj_Sf : Γ ⊓ v ∈ᴮ y ≤ is_surj S y f :=
    inf_le_left.trans (H_surj.trans inf_le_right)
  have hv_mem_y : Γ ⊓ v ∈ᴮ y ≤ v ∈ᴮ y := inf_le_right
  have hget_w : _ ≤ ⨆ w, w ∈ᴮ S ⊓ pair w v ∈ᴮ f :=
    le_trans (le_inf (le_trans hsurj_Sf (iInf_le _ v)) hv_mem_y) bv_imp_elim
  -- Carry context through w
  apply le_trans (le_inf hget_w le_rfl)
  rw [iSup_inf_eq']; apply iSup_le; intro w
  -- ctx_w = (w ∈ S ⊓ pair w v ∈ f) ⊓ ctx₀
  set ctx_w := (w ∈ᴮ S ⊓ pair w v ∈ᴮ f) ⊓ (Γ ⊓ v ∈ᴮ y)
  have hw_mem_S : ctx_w ≤ w ∈ᴮ S := inf_le_left.trans inf_le_left
  have hpair_wv_f : ctx_w ≤ pair w v ∈ᴮ f := inf_le_left.trans inf_le_right
  -- w ∈ x from H_S : S ⊆ x
  have hw_mem_x : ctx_w ≤ w ∈ᴮ x :=
    mem_of_mem_subset (inf_le_right.trans (inf_le_left.trans H_S)) hw_mem_S
  -- Get index i from w ∈ x
  apply le_trans (le_inf (hw_mem_x.trans (le_of_eq mem_unfold)) le_rfl)
  rw [iSup_inf_eq']; apply iSup_le; intro i
  -- ctx_i = (x.bval i ⊓ w =ᴮ x.func i) ⊓ ctx_w
  set ctx_i := (x.bval i ⊓ w =ᴮ x.func i) ⊓ ctx_w
  have hxi_bval : ctx_i ≤ x.bval i := inf_le_left.trans inf_le_left
  have hw_xi : ctx_i ≤ w =ᴮ x.func i := inf_le_left.trans inf_le_right
  -- Get index j from v ∈ y
  apply le_trans (le_inf ((inf_le_right.trans (inf_le_right.trans hv_mem_y)).trans
    (le_of_eq mem_unfold)) le_rfl)
  rw [iSup_inf_eq']; apply iSup_le; intro j
  -- ctx_j = (y.bval j ⊓ v =ᴮ y.func j) ⊓ ctx_i
  set ctx_j := (y.bval j ⊓ v =ᴮ y.func j) ⊓ ctx_i
  have hyj_bval : ctx_j ≤ y.bval j := inf_le_left.trans inf_le_left
  have hv_yj : ctx_j ≤ v =ᴮ y.func j := inf_le_left.trans inf_le_right
  -- xi ∈ S: from hw_xi and hw_mem_S (rewrite w =ᴮ xi to get xi ∈ S from w ∈ S)
  have hxi_mem_S : ctx_j ≤ x.func i ∈ᴮ S :=
    bv_rw' (H := bv_symm (inf_le_right.trans hw_xi))
      (h_congr := B_ext_mem_left)
      (H_new := inf_le_right.trans (inf_le_right.trans hw_mem_S))
  -- pair (x.func i) (y.func j) ∈ f: rewrite pair w v using w=xi and v=yj
  have hpair_ij_f : ctx_j ≤ pair (x.func i) (y.func j) ∈ᴮ f :=
    bv_rw' (H := bv_symm (pair_congr (inf_le_right.trans hw_xi) hv_yj))
      (h_congr := B_ext_mem_left)
      (H_new := inf_le_right.trans (inf_le_right.trans hpair_wv_f))
  -- Provide x.func i as witness for w in is_surj, with pair (x.func i) v ∈ pe
  apply le_iSup_of_le (x.func i)
  refine le_inf ?_ ?_
  · -- x.func i ∈ x: from x.bval i
    rw [mem_unfold]; apply le_iSup_of_le i
    exact le_inf (inf_le_right.trans hxi_bval) bv_refl
  · -- pair (x.func i) v ∈ pe: first show pair (x.func i) (y.func j) ∈ pe, then rewrite v =ᴮ y.func j
    apply bv_rw' (H := hv_yj) (h_congr := B_ext_pair_mem_right)
    show ctx_j ≤ pair (x.func i) (y.func j) ∈ᴮ subset.mk φ
    rw [mem_subset.mk_iff]; apply le_iSup_of_le (i, j)
    simp only [prod_func, prod_bval]
    refine le_inf bv_refl (le_inf ?_ (le_inf (inf_le_right.trans hxi_bval) hyj_bval))
    -- φ (i, j): (xi ∈ S ⟹ pair xi yj ∈ f) ⊓ ((xi ∈ S)ᶜ ⟹ yj = b)
    exact le_inf (bv_imp_intro_lemma (le_trans inf_le_left hpair_ij_f))
      (bv_imp_intro_lemma (bv_exfalso
        (le_trans (le_inf (inf_le_left.trans hxi_mem_S) inf_le_right)
          (le_of_eq inf_compl_eq_bot))))

-- src/bvm_extras.lean:1209
lemma pointed_extension_spec {x y : bSet 𝔹} {Γ : 𝔹} {S f b : bSet 𝔹}
    (H_b : Γ ≤ b ∈ᴮ y) (H_S : Γ ≤ S ⊆ᴮ x)
    (H_surj : Γ ≤ is_func' S y f ⊓ is_surj S y f) :
    Γ ≤ surjects_onto x y :=
  le_iSup_of_le (pointed_extension b H_b H_S H_surj)
    (le_inf (pointed_extension_is_func' H_b H_S H_surj)
            (pointed_extension_is_surj H_b H_S H_surj))

-- src/bvm_extras.lean:1220
lemma surjects_onto_of_larger_than_and_exists_mem {x y : bSet 𝔹} {Γ : 𝔹}
    (H_larger_than : Γ ≤ larger_than x y) (H_nonempty : Γ ≤ ⨆ w, w ∈ᴮ y) :
    Γ ≤ surjects_onto x y := by
  -- Extract b from H_nonempty = ⨆ w, w ∈ y
  obtain ⟨b, Hb⟩ := exists_convert H_nonempty B_ext_mem_left
  -- Extract S and f from H_larger_than = ⨆ S, ⨆ f, S ⊆ x ⊓ is_func' S y f ⊓ is_surj S y f
  -- via carry-context
  simp only [larger_than] at H_larger_than
  apply le_trans (le_inf H_larger_than le_rfl)
  rw [iSup_inf_eq']; apply iSup_le; intro S
  simp_rw [iSup_inf_eq']; apply iSup_le; intro f
  -- ctx = (S ⊆ x ⊓ is_func' S y f ⊓ is_surj S y f) ⊓ Γ
  -- also need b ∈ y: carry it in from Hb
  apply le_trans (le_inf (inf_le_right.trans Hb) le_rfl)
  -- ctx_b = (b ∈ y) ⊓ ((S ⊆ x ⊓ is_func' S y f ⊓ is_surj S y f) ⊓ Γ)
  apply pointed_extension_spec
  · exact inf_le_left  -- b ∈ y
  · exact inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))  -- S ⊆ x
  · -- is_func' S y f ⊓ is_surj S y f
    exact le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
                 (inf_le_right.trans (inf_le_left.trans inf_le_right))

-- src/bvm_extras.lean:1230
lemma larger_than_of_surjects_onto {x y : bSet 𝔹} {Γ} (H_surj : Γ ≤ surjects_onto x y) :
    Γ ≤ larger_than x y := by
  -- surjects_onto x y = ⨆ f, is_func' x y f ⊓ is_surj x y f
  -- larger_than x y = ⨆ S, ⨆ f, S ⊆ x ⊓ is_func' S y f ⊓ is_surj S y f
  -- Witness: S = x, using H_surj's f
  unfold larger_than
  apply le_trans H_surj
  apply iSup_le; intro f
  apply le_iSup_of_le x
  apply le_iSup_of_le f
  -- Need: is_func' x y f ⊓ is_surj x y f ≤ x ⊆ x ⊓ is_func' x y f ⊓ is_surj x y f
  apply le_inf (le_inf ?_ inf_le_left) inf_le_right
  exact le_top.trans subset_self

-- src/bvm_extras.lean:1238


-- src/bvm_extras.lean:1273
lemma check_not_is_surj {x y f : PSet.{u}} (H : ¬ PSet.is_surj x y f) :
    ∀ {Γ : 𝔹}, Γ ≤ is_surj (check x) (check y) (check f) → Γ ≤ (⊥ : 𝔹) := by
  -- Unfold PSet.is_surj and negate
  simp only [PSet.is_surj] at H
  push_neg at H
  obtain ⟨b, Hb₁, Hb₂⟩ := H
  -- Convert Hb₂ to pSet_pair form: ∀ a ∈ x, pSet_pair a b ∉ f
  have Hb₂' : ∀ a : PSet.{u}, a ∈ x → PSet.pSet_pair a b ∉ f := by
    intro a ha hm
    apply Hb₂ a ha
    rwa [← PSet.pSet_pair_sound, ← PSet.mem_iff]
  intro Γ H_surj
  -- From is_surj applied to check b ∈ check y
  have hb_mem : Γ ≤ check b ∈ᴮ check y := check_mem Hb₁
  have h_spec : Γ ≤ check b ∈ᴮ check y ⟹ ⨆ w, w ∈ᴮ check x ⊓ pair w (check b) ∈ᴮ check f :=
    le_trans H_surj (iInf_le _ (check b))
  have h_ex : Γ ≤ ⨆ w, w ∈ᴮ check x ⊓ pair w (check b) ∈ᴮ check f :=
    le_trans (le_inf h_spec hb_mem) bv_imp_elim
  -- Rewrite to indexed form: ⨆ i : (check x).type, ...
  rw [← @bounded_exists _ _ (check x) (fun w => pair w (check b) ∈ᴮ check f)
      (h_congr := B_ext_pair_mem_left)] at h_ex
  -- h_ex : Γ ≤ ⨆ i : (check x).type, (check x).bval i ⊓ pair ((check x).func i) (check b) ∈ check f
  -- Each term is ≤ ⊥ since pair (check (x.Func (check_cast i))) (check b) ∉ check f
  apply le_trans h_ex
  apply iSup_le; intro i_a
  simp only [check_bval_top, top_inf_eq, check_func]
  -- Goal: pair (check (x.Func (check_cast i_a))) (check b) ∈ᴮ check f ≤ ⊥
  have hxa_mem : x.Func (check_cast i_a) ∈ x := PSet.func_mem x (check_cast i_a)
  have hpair_not : PSet.pSet_pair (x.Func (check_cast i_a)) b ∉ f := Hb₂' _ hxa_mem
  rw [← check_pset_pair_eq]
  exact check_not_mem hpair_not le_rfl

-- src/bvm_extras.lean:1291


-- ============================================================
-- src/bvm_extras.lean lines 1300-1900
-- ============================================================

-- src/bvm_extras.lean:1301
-- Given a surjection f : x ↠ z and an injection g : y ↪ z, lift f along g to a surjection f' : x ↠ y.


-- src/bvm_extras.lean:1306
lemma ex_witness_of_mem_lift_surj_inj {x y z f g : bSet 𝔹} {Γ : 𝔹} {w₁ w₂ : bSet 𝔹}
    {H_surj : Γ ≤ is_surj x z f} {H_inj : Γ ≤ is_inj g}
    (_H_is_func'_f : Γ ≤ is_func' x z f)
    (H : Γ ≤ pair w₁ w₂ ∈ᴮ (lift_surj_inj y H_surj H_inj)) :
    Γ ≤ ⨆ w, (w ∈ᴮ z ⊓ (pair w₁ w ∈ᴮ f) ⊓ (pair w₂ w ∈ᴮ g)) := by
  unfold lift_surj_inj at H
  rw [mem_subset.mk_iff] at H
  apply H.trans
  apply iSup_le; intro pr; obtain ⟨i, j⟩ := pr
  simp only [prod_func, prod_bval]
  -- Context: pair w₁ w₂ =ᴮ pair (x.func i) (y.func j) ⊓
  --           (⨆ w, w ∈ z ⊓ pair (x.func i) w ∈ f ⊓ pair (y.func j) w ∈ g) ⊓ (x.bval i ⊓ y.bval j)
  -- Extract: w₁ =ᴮ x.func i (eq_of_eq_pair_left) and w₂ =ᴮ y.func j (eq_of_eq_pair_right)
  -- After simp, goal is (A ⊓ B) ⊓ C ≤ ⨆ w, ...
  -- where A = pair w₁ w₂ =ᴮ pair (x.func i) (y.func j), B = ⨆ w..., C = bval
  -- Use `le_trans inf_le_left X` for dropping C, then `le_trans inf_le_left/right` for A or B
  -- After simp, goal is: A ⊓ (B ⊓ C) ≤ ⨆ w, w ∈ z ⊓ pair w₁ w ∈ f ⊓ pair w₂ w ∈ g
  -- where A = pair w₁ w₂ =ᴮ pair xi yj, B = ⨆ w (inner), C = x.bval i ⊓ y.bval j
  have hw1 : pair w₁ w₂ =ᴮ pair (x.func i) (y.func j) ⊓
      ((⨆ w, w ∈ᴮ z ⊓ pair (x.func i) w ∈ᴮ f ⊓ pair (y.func j) w ∈ᴮ g) ⊓ (x.bval i ⊓ y.bval j))
      ≤ w₁ =ᴮ x.func i :=
    inf_le_left.trans eq_of_eq_pair_left
  have hw2 : pair w₁ w₂ =ᴮ pair (x.func i) (y.func j) ⊓
      ((⨆ w, w ∈ᴮ z ⊓ pair (x.func i) w ∈ᴮ f ⊓ pair (y.func j) w ∈ᴮ g) ⊓ (x.bval i ⊓ y.bval j))
      ≤ w₂ =ᴮ y.func j :=
    inf_le_left.trans eq_of_eq_pair_right
  have hsupr : pair w₁ w₂ =ᴮ pair (x.func i) (y.func j) ⊓
      ((⨆ w, w ∈ᴮ z ⊓ pair (x.func i) w ∈ᴮ f ⊓ pair (y.func j) w ∈ᴮ g) ⊓ (x.bval i ⊓ y.bval j))
      ≤ ⨆ w, w ∈ᴮ z ⊓ pair (x.func i) w ∈ᴮ f ⊓ pair (y.func j) w ∈ᴮ g :=
    inf_le_right.trans inf_le_left
  -- Carry context then substitute
  -- Goal: A ⊓ (B ⊓ C) ≤ ⨆ w, w ∈ z ⊓ pair w₁ w ∈ f ⊓ pair w₂ w ∈ g
  -- where A = pair w₁ w₂ =ᴮ pair xi yj, B = ⨆ w (inner), C = x.bval i ⊓ y.bval j
  apply (le_inf hsupr le_rfl).trans
  apply (iSup_inf_eq _ _).le.trans
  apply iSup_le; intro w
  apply le_iSup_of_le w
  -- Goal: (inner_w ∈ z ⊓ pair xi w ∈ f ⊓ pair yj w ∈ g) ⊓ (A ⊓ (B ⊓ C)) ≤ w ∈ z ⊓ pair w₁ w ∈ f ⊓ pair w₂ w ∈ g
  refine le_inf (le_inf ?_ ?_) ?_
  · -- w ∈ z: via (inner_w ∈ z ⊓ ...) ⊓ ... ≤ inner_w ∈ z ⊓ ... ≤ w ∈ z ⊓ ... ≤ w ∈ z
    exact inf_le_left.trans (inf_le_left.trans inf_le_left)
  · -- pair w₁ w ∈ f: inner D = ((w ∈ z) ⊓ pair xi w ∈ f) ⊓ pair yj w ∈ g
    -- pair xi w ∈ f: inf_le_left.trans inf_le_right on D, then inf_le_left on D ⊓ F
    exact bv_rw' (H := inf_le_right.trans hw1) (h_congr := B_ext_pair_mem_left)
      (H_new := inf_le_left.trans (inf_le_left.trans inf_le_right))
  · -- pair w₂ w ∈ g: pair yj w ∈ g = inf_le_right on D, then inf_le_left on D ⊓ F
    exact bv_rw' (H := inf_le_right.trans hw2) (h_congr := B_ext_pair_mem_left)
      (H_new := inf_le_left.trans inf_le_right)

-- src/bvm_extras.lean:1318
lemma mem_lift_surj_inj_iff {x y z f g : bSet 𝔹} {Γ : 𝔹} {w₁ w₂ : bSet 𝔹}
    {H_surj : Γ ≤ is_surj x z f} {H_inj : Γ ≤ is_inj g}
    (H_is_func'_f : Γ ≤ is_func' x z f) {H_mem₁ : Γ ≤ w₁ ∈ᴮ x} {H_mem₂ : Γ ≤ w₂ ∈ᴮ y} :
    Γ ≤ pair w₁ w₂ ∈ᴮ (lift_surj_inj y H_surj H_inj) ↔
      Γ ≤ ⨆ w, (w ∈ᴮ z ⊓ (pair w₁ w ∈ᴮ f) ⊓ (pair w₂ w ∈ᴮ g)) := by
  constructor
  · exact ex_witness_of_mem_lift_surj_inj H_is_func'_f
  · intro H_ex
    -- Use subst_congr_mem_left' to reduce to pair (x.func i) (y.func j) membership
    rw [mem_unfold] at H_mem₁ H_mem₂
    -- Extract i, j using carry-context pattern
    apply le_trans (le_inf (le_inf H_ex H_mem₁) H_mem₂)
    rw [inf_iSup_eq']; apply iSup_le; intro j
    rw [inf_iSup_eq', iSup_inf_eq']; apply iSup_le; intro i
    rw [iSup_inf_eq', iSup_inf_eq']; apply iSup_le; intro w
    -- Now: (D_w ⊓ E_i) ⊓ F_j ≤ pair w₁ w₂ ∈ lift_surj_inj
    -- Strategy: show pair (x.func i) (y.func j) ∈ lift_surj_inj first, then use subst_congr_mem_left'
    have hw1xi : (w ∈ᴮ z ⊓ pair w₁ w ∈ᴮ f ⊓ pair w₂ w ∈ᴮ g ⊓ (x.bval i ⊓ w₁ =ᴮ x.func i)) ⊓
        (y.bval j ⊓ w₂ =ᴮ y.func j) ≤ w₁ =ᴮ x.func i :=
      inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hw2yj : (w ∈ᴮ z ⊓ pair w₁ w ∈ᴮ f ⊓ pair w₂ w ∈ᴮ g ⊓ (x.bval i ⊓ w₁ =ᴮ x.func i)) ⊓
        (y.bval j ⊓ w₂ =ᴮ y.func j) ≤ w₂ =ᴮ y.func j :=
      inf_le_right.trans inf_le_right
    -- Prove pair (x.func i) (y.func j) ∈ lift_surj_inj first, then use subst_congr
    have hmem_ij : (w ∈ᴮ z ⊓ pair w₁ w ∈ᴮ f ⊓ pair w₂ w ∈ᴮ g ⊓ (x.bval i ⊓ w₁ =ᴮ x.func i)) ⊓
        (y.bval j ⊓ w₂ =ᴮ y.func j) ≤
        pair (x.func i) (y.func j) ∈ᴮ lift_surj_inj y H_surj H_inj := by
      unfold lift_surj_inj; rw [mem_subset.mk_iff]
      apply le_iSup_of_le (i, j)
      -- Goal: ctx ≤ pair (x.func i) (y.func j) =ᴮ (prod x y).func (i,j) ⊓ (φ(i,j) ⊓ bvals)
      -- Here pair xi yj =ᴮ pair xi yj = ⊤
      -- Use simp to evaluate bv_eq
      simp only [bv_eq_refl, prod_func, prod_bval, top_inf_eq]
      -- After simp: pair xi yj =ᴮ pair xi yj = ⊤, so the first component vanishes
      -- ctx = (D_w ⊓ E_i) ⊓ F_j where D_w = ((w∈z ⊓ pair w₁ w ∈ f) ⊓ pair w₂ w ∈ g)
      -- E_i = x.bval i ⊓ w₁ =ᴮ x.func i, F_j = y.bval j ⊓ w₂ =ᴮ y.func j
      have hDw : (w ∈ᴮ z ⊓ pair w₁ w ∈ᴮ f ⊓ pair w₂ w ∈ᴮ g ⊓ (x.bval i ⊓ w₁ =ᴮ x.func i)) ⊓
          (y.bval j ⊓ w₂ =ᴮ y.func j) ≤
          w ∈ᴮ z ⊓ pair w₁ w ∈ᴮ f ⊓ pair w₂ w ∈ᴮ g := inf_le_left.trans inf_le_left
      refine le_inf ?_ ?_
      · apply bv_use w
        refine le_inf (le_inf ?_ ?_) ?_
        · exact hDw.trans (inf_le_left.trans inf_le_left)
        · exact bv_rw' (H := bv_symm hw1xi) (h_congr := B_ext_pair_mem_left)
            (H_new := hDw.trans (inf_le_left.trans inf_le_right))
        · exact bv_rw' (H := bv_symm hw2yj) (h_congr := B_ext_pair_mem_left)
            (H_new := hDw.trans inf_le_right)
      · exact le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
          (inf_le_right.trans inf_le_left)
    -- Now use subst_congr_mem_left' to convert from pair xi yj to pair w₁ w₂
    exact subst_congr_mem_left' (bv_symm (pair_congr hw1xi hw2yj)) hmem_ij

-- src/bvm_extras.lean:1346
lemma lift_surj_inj_is_func {x y z f g : bSet 𝔹} {Γ : 𝔹}
    {H_surj : Γ ≤ is_surj x z f} {H_inj : Γ ≤ is_inj g}
    (H_is_func_f : Γ ≤ is_func' x z f) :
    Γ ≤ is_func (lift_surj_inj y H_surj H_inj) := by
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction, ← deduction]
  -- ctx = ((Γ ⊓ (mem₁ ⊓ mem₂)) ⊓ w₁ = w₂)
  -- Use exists_convert to extract witnesses c₁ and c₂ classically from the full ctx
  have H_gr₁ : (Γ ⊓ (pair w₁ v₁ ∈ᴮ lift_surj_inj y H_surj H_inj ⊓
      pair w₂ v₂ ∈ᴮ lift_surj_inj y H_surj H_inj)) ⊓ w₁ =ᴮ w₂ ≤
      ⨆ c₁, (c₁ ∈ᴮ z ⊓ pair w₁ c₁ ∈ᴮ f ⊓ pair v₁ c₁ ∈ᴮ g) :=
    inf_le_left.trans (@ex_witness_of_mem_lift_surj_inj 𝔹 _ x y z f g
      (Γ ⊓ (pair w₁ v₁ ∈ᴮ lift_surj_inj y H_surj H_inj ⊓
             pair w₂ v₂ ∈ᴮ lift_surj_inj y H_surj H_inj))
      w₁ v₁ (le_trans inf_le_left H_surj) (le_trans inf_le_left H_inj)
      (le_trans inf_le_left H_is_func_f) (inf_le_right.trans inf_le_left))
  have H_gr₂ : (Γ ⊓ (pair w₁ v₁ ∈ᴮ lift_surj_inj y H_surj H_inj ⊓
      pair w₂ v₂ ∈ᴮ lift_surj_inj y H_surj H_inj)) ⊓ w₁ =ᴮ w₂ ≤
      ⨆ c₂, (c₂ ∈ᴮ z ⊓ pair w₂ c₂ ∈ᴮ f ⊓ pair v₂ c₂ ∈ᴮ g) :=
    inf_le_left.trans (@ex_witness_of_mem_lift_surj_inj 𝔹 _ x y z f g
      (Γ ⊓ (pair w₁ v₁ ∈ᴮ lift_surj_inj y H_surj H_inj ⊓
             pair w₂ v₂ ∈ᴮ lift_surj_inj y H_surj H_inj))
      w₂ v₂ (le_trans inf_le_left H_surj) (le_trans inf_le_left H_inj)
      (le_trans inf_le_left H_is_func_f) (inf_le_right.trans inf_le_right))
  -- Extract witnesses c₁, c₂ classically
  obtain ⟨c₁, Hc₁⟩ := exists_convert H_gr₁
    (B_ext_inf (B_ext_inf B_ext_mem_left B_ext_pair_mem_right) B_ext_pair_mem_right)
  obtain ⟨c₂, Hc₂⟩ := exists_convert H_gr₂
    (B_ext_inf (B_ext_inf B_ext_mem_left B_ext_pair_mem_right) B_ext_pair_mem_right)
  -- Hc₁ : ctx ≤ c₁ ∈ z ⊓ pair w₁ c₁ ∈ f ⊓ pair v₁ c₁ ∈ g
  -- Hc₂ : ctx ≤ c₂ ∈ z ⊓ pair w₂ c₂ ∈ f ⊓ pair v₂ c₂ ∈ g
  have hw₁c₁_f : _ ≤ pair w₁ c₁ ∈ᴮ f := Hc₁.trans (inf_le_left.trans inf_le_right)
  have hw₂c₂_f : _ ≤ pair w₂ c₂ ∈ᴮ f := Hc₂.trans (inf_le_left.trans inf_le_right)
  have hv₁c₁_g : _ ≤ pair v₁ c₁ ∈ᴮ g := Hc₁.trans inf_le_right
  have hv₂c₂_g : _ ≤ pair v₂ c₂ ∈ᴮ g := Hc₂.trans inf_le_right
  have hw₁w₂ : (Γ ⊓ (pair w₁ v₁ ∈ᴮ lift_surj_inj y H_surj H_inj ⊓
      pair w₂ v₂ ∈ᴮ lift_surj_inj y H_surj H_inj)) ⊓ w₁ =ᴮ w₂ ≤ w₁ =ᴮ w₂ := inf_le_right
  -- Prove c₁ = c₂ via is_func' f (using that ctx ≤ Γ ≤ is_func' x z f)
  have hfunc' : (Γ ⊓ (pair w₁ v₁ ∈ᴮ lift_surj_inj y H_surj H_inj ⊓
      pair w₂ v₂ ∈ᴮ lift_surj_inj y H_surj H_inj)) ⊓ w₁ =ᴮ w₂ ≤ is_func' x z f :=
    inf_le_left.trans (inf_le_left.trans H_is_func_f)
  have hinj : (Γ ⊓ (pair w₁ v₁ ∈ᴮ lift_surj_inj y H_surj H_inj ⊓
      pair w₂ v₂ ∈ᴮ lift_surj_inj y H_surj H_inj)) ⊓ w₁ =ᴮ w₂ ≤ is_inj g :=
    inf_le_left.trans (inf_le_left.trans H_inj)
  have hc₁c₂ := eq_of_is_func'_of_eq hfunc' hw₁w₂ hw₁c₁_f hw₂c₂_f
  exact eq_of_is_inj_of_eq hinj hc₁c₂ hv₁c₁_g hv₂c₂_g

-- src/bvm_extras.lean:1362
lemma lift_surj_inj_is_total {y z f g S : bSet 𝔹} {Γ : 𝔹}
    (H_surj : Γ ≤ is_surj S z f) (H_inj : Γ ≤ is_inj g) (H_is_func_f : Γ ≤ is_func' S z f) :
    Γ ≤ is_total (subset.mk (fun i : S.type =>
      ⨆ b, b ∈ᴮ y ⊓ ⨆ c, c ∈ᴮ z ⊓ pair (S.func i) c ∈ᴮ f ⊓ pair b c ∈ᴮ g)) y
      (lift_surj_inj y H_surj H_inj) := by
  unfold is_total
  apply le_iInf; intro w₁; rw [← deduction]
  -- ctx₀ = Γ ⊓ (w₁ ∈ subset.mk φ)
  -- Use carry-context to extract i (S.type), b (bSet), j (y.type)
  apply le_trans (le_inf (mem_subset.mk_iff.mp inf_le_right) le_rfl)
  -- Goal: (⨆ i : S.type, w₁ =ᴮ S.func i ⊓ (φ i ⊓ S.bval i)) ⊓ ctx₀ ≤ ⨆ b, b ∈ y ⊓ pair w₁ b ∈ lift_surj_inj
  rw [iSup_inf_eq']; apply iSup_le; intro i
  -- ctx_i = (w₁ =ᴮ S.func i ⊓ (φ i ⊓ S.bval i)) ⊓ ctx₀
  -- Extract b from φ i = ⨆ b, b ∈ y ⊓ ⨆ c, c ∈ z ⊓ pair (S.func i) c ∈ f ⊓ pair b c ∈ g
  apply le_trans (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left)) le_rfl)
  -- (⨆ b, b ∈ y ⊓ ...) ⊓ ctx_i
  rw [iSup_inf_eq']; apply iSup_le; intro b
  -- ctx_b = (b ∈ y ⊓ ⨆ c, ...) ⊓ ctx_i
  apply le_iSup_of_le b
  refine le_inf (inf_le_left.trans inf_le_left) ?_
  -- pair w₁ b ∈ lift_surj_inj: extract j from b ∈ y via carry-context
  -- b ∈ y as iSup: need to distribute it
  have H_b_mem_y : (b ∈ᴮ y ⊓ ⨆ c, c ∈ᴮ z ⊓ pair (S.func i) c ∈ᴮ f ⊓ pair b c ∈ᴮ g) ⊓
      ((w₁ =ᴮ S.func i ⊓ ((⨆ b', b' ∈ᴮ y ⊓ ⨆ c, c ∈ᴮ z ⊓ pair (S.func i) c ∈ᴮ f ⊓
        pair b' c ∈ᴮ g) ⊓ S.bval i)) ⊓
        (Γ ⊓ w₁ ∈ᴮ subset.mk (fun i : S.type =>
          ⨆ b', b' ∈ᴮ y ⊓ ⨆ c, c ∈ᴮ z ⊓ pair (S.func i) c ∈ᴮ f ⊓ pair b' c ∈ᴮ g))) ≤
      ⨆ j : y.type, y.bval j ⊓ b =ᴮ y.func j := by
    rw [← mem_unfold]; exact inf_le_left.trans inf_le_left
  apply le_trans (le_inf H_b_mem_y le_rfl)
  rw [iSup_inf_eq']; apply iSup_le; intro j
  -- ctx_j = (y.bval j ⊓ b =ᴮ y.func j) ⊓ ctx_b
  -- Prove pair w₁ b ∈ lift_surj_inj using subst_congr_mem_left'
  -- First prove pair (S.func i) (y.func j) ∈ lift_surj_inj (with bv_eq_refl), then convert
  apply subst_congr_mem_left' (bv_symm (pair_congr
    (show _ ≤ w₁ =ᴮ S.func i from inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)))
    (show _ ≤ b =ᴮ y.func j from inf_le_left.trans inf_le_right)))
  -- Prove pair (S.func i) (y.func j) ∈ lift_surj_inj
  unfold lift_surj_inj; rw [mem_subset.mk_iff]
  apply le_iSup_of_le (i, j)
  simp only [bv_eq_refl, prod_func, prod_bval, top_inf_eq]
  -- ctx_j ≤ (⨆ c, c ∈ z ⊓ pair (S.func i) c ∈ f ⊓ pair (y.func j) c ∈ g) ⊓ (S.bval i ⊓ y.bval j)
  refine le_inf ?_ (le_inf ?_ ?_)
  · -- ⨆ c, c ∈ z ⊓ pair (S.func i) c ∈ f ⊓ pair (y.func j) c ∈ g
    apply le_trans (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right)) le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro c
    apply le_iSup_of_le c
    refine le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_left.trans (inf_le_left.trans inf_le_right))) ?_
    -- pair (y.func j) c ∈ g from pair b c ∈ g and b =ᴮ y.func j
    -- pair b c ∈ g: ctx_c ≤ A ≤ pair b c ∈ g = inf_le_left.trans inf_le_right
    -- b =ᴮ y.func j: from ctx_j → inf_le_left.trans inf_le_right, ctx_c → ctx_j via inf_le_right
    exact bv_rw' (H := bv_symm (inf_le_right.trans (inf_le_left.trans inf_le_right)))
      (ϕ := fun w => pair w c ∈ᴮ g) (h_congr := B_ext_pair_mem_left)
      (H_new := inf_le_left.trans inf_le_right)
  · -- S.bval i: ctx_j → ctx_b → ctx_i → (w₁ =ᴮ S.func i ⊓ (...⊓ S.bval i)) → ...⊓ S.bval i → S.bval i
    exact inf_le_right.trans (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))
  · -- y.bval j: ctx_j → y.bval j ⊓ b =ᴮ y.func j → y.bval j
    exact inf_le_left.trans inf_le_left

-- src/bvm_extras.lean:1375
lemma lift_surj_inj_is_surj {y z f g S : bSet 𝔹} {Γ : 𝔹}
    (H_surj : Γ ≤ is_surj S z f) (H_inj : Γ ≤ is_inj g)
    (H_is_func_f : Γ ≤ is_func' S z f) (H_is_func_g : Γ ≤ is_func' y z g) :
    Γ ≤ is_surj (subset.mk (fun i : S.type =>
      ⨆ b, b ∈ᴮ y ⊓ ⨆ c, c ∈ᴮ z ⊓ pair (S.func i) c ∈ᴮ f ⊓ pair b c ∈ᴮ g)) y
      (lift_surj_inj y H_surj H_inj) := by
  unfold is_surj
  apply le_iInf; intro b; rw [← deduction]
  -- ctx₀ = Γ ⊓ b ∈ y
  -- Goal: ctx₀ ≤ ⨆ v, v ∈ subset.mk φ ⊓ pair v b ∈ lift_surj_inj y H_surj H_inj
  -- Step 1: get w₂ ∈ z ⊓ pair b w₂ ∈ g via is_total g
  have H_tot_g : Γ ⊓ b ∈ᴮ y ≤ ⨆ w₂, w₂ ∈ᴮ z ⊓ pair b w₂ ∈ᴮ g :=
    le_trans (le_inf (inf_le_left.trans (le_trans (is_total_of_is_func' H_is_func_g)
      (iInf_le _ b))) inf_le_right) bv_imp_elim
  obtain ⟨w₂, Hw₂⟩ := exists_convert H_tot_g
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  -- Hw₂ : ctx₀ ≤ w₂ ∈ z ⊓ pair b w₂ ∈ g
  -- Step 2: get v ∈ S ⊓ pair v w₂ ∈ f via H_surj applied at w₂
  have H_surj_w₂ : Γ ⊓ b ∈ᴮ y ≤ ⨆ v, v ∈ᴮ S ⊓ pair v w₂ ∈ᴮ f :=
    le_trans (le_inf (inf_le_left.trans (le_trans H_surj (iInf_le _ w₂)))
      (Hw₂.trans inf_le_left)) bv_imp_elim
  obtain ⟨v, Hv⟩ := exists_convert H_surj_w₂
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)
  -- Hv : ctx₀ ≤ v ∈ S ⊓ pair v w₂ ∈ f
  -- Provide v as the output
  apply le_iSup_of_le v
  refine le_inf ?_ ?_
  · -- v ∈ subset.mk φ: expand v ∈ S to ⨆ i, S.bval i ⊓ v =ᴮ S.func i, extract i
    have Hv_mem_S : Γ ⊓ b ∈ᴮ y ≤ ⨆ i : S.type, S.bval i ⊓ v =ᴮ S.func i := by
      rw [← mem_unfold]; exact Hv.trans inf_le_left
    -- Use carry-context to extract i
    apply le_trans (le_inf Hv_mem_S le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro i
    -- ctx_i = (S.bval i ⊓ v =ᴮ S.func i) ⊓ ctx₀
    rw [mem_subset.mk_iff]
    apply le_iSup_of_le i
    -- Goal: ctx_i ≤ v =ᴮ S.func i ⊓ (φ i ⊓ S.bval i)
    -- where φ i = ⨆ b', b' ∈ y ⊓ ⨆ c, c ∈ z ⊓ pair (S.func i) c ∈ f ⊓ pair b' c ∈ g
    refine le_inf (inf_le_left.trans inf_le_right) (le_inf ?_ (inf_le_left.trans inf_le_left))
    -- φ i: use bv_use b, then bv_use w₂
    apply le_iSup_of_le b
    refine le_inf (inf_le_right.trans inf_le_right) ?_
    apply le_iSup_of_le w₂
    refine le_inf (le_inf (inf_le_right.trans (Hw₂.trans inf_le_left)) ?_)
      (inf_le_right.trans (Hw₂.trans inf_le_right))
    -- pair (S.func i) w₂ ∈ f: from pair v w₂ ∈ f and v =ᴮ S.func i
    -- v =ᴮ S.func i: from (S.bval i ⊓ v =ᴮ S.func i) = inf_le_left.trans inf_le_right
    exact bv_rw' (H := bv_symm (inf_le_left.trans inf_le_right))
      (ϕ := fun w => pair w w₂ ∈ᴮ f) (h_congr := B_ext_pair_mem_left)
      (H_new := inf_le_right.trans (Hv.trans inf_le_right))
  · -- pair v b ∈ lift_surj_inj y H_surj H_inj
    -- Use mem_lift_surj_inj_iff.mpr with witness w₂
    apply (mem_lift_surj_inj_iff (H_surj := le_trans inf_le_left H_surj)
        (H_inj := le_trans inf_le_left H_inj)
        (H_is_func'_f := le_trans inf_le_left H_is_func_f)
        (H_mem₁ := Hv.trans inf_le_left)
        (H_mem₂ := inf_le_right)).mpr
    apply le_iSup_of_le w₂
    exact le_inf (le_inf (Hw₂.trans inf_le_left) (Hv.trans inf_le_right))
      (Hw₂.trans inf_le_right)

-- src/bvm_extras.lean:1404
def extend_surj_inj {x z f g : bSet 𝔹} (y : bSet 𝔹) {Γ : 𝔹}
    (_H_surj : Γ ≤ is_surj x z f) (_H_inj : Γ ≤ is_inj g) : bSet 𝔹 :=
  @subset.mk _ _ (prod y z)
    (fun p => ⨆ w, w ∈ᴮ x ⊓ (pair w (z.func p.2)) ∈ᴮ f ⊓
                           (pair w (y.func p.1) ∈ᴮ g))

-- src/bvm_extras.lean:1410
lemma ex_witness_of_mem_extend_surj_inj {x y z f g : bSet 𝔹} {Γ : 𝔹}
    {H_surj : Γ ≤ is_surj x z f} {H_inj : Γ ≤ is_inj g}
    {w₁ w₂ : bSet 𝔹}
    (H_is_func'_f : Γ ≤ is_func' x z f)
    (H : Γ ≤ pair w₁ w₂ ∈ᴮ extend_surj_inj y H_surj H_inj) :
    Γ ≤ ⨆ w, (w ∈ᴮ x ⊓ (pair w w₁ ∈ᴮ g) ⊓ (pair w w₂ ∈ᴮ f)) := by
  unfold extend_surj_inj at H
  rw [mem_subset.mk_iff] at H
  apply H.trans
  apply iSup_le; intro pr; obtain ⟨i, j⟩ := pr
  simp only [prod_func, prod_bval]
  -- Goal: A ⊓ (B ⊓ C) ≤ ⨆ w, w ∈ x ⊓ pair w w₁ ∈ g ⊓ pair w w₂ ∈ f
  -- A = pair w₁ w₂ =ᴮ pair (y.func i) (z.func j), B = inner iSup, C = bvals
  -- w₁ =ᴮ y.func i, w₂ =ᴮ z.func j
  have hw1 : pair w₁ w₂ =ᴮ pair (y.func i) (z.func j) ⊓
      ((⨆ w, w ∈ᴮ x ⊓ pair w (z.func j) ∈ᴮ f ⊓ pair w (y.func i) ∈ᴮ g) ⊓ (y.bval i ⊓ z.bval j))
      ≤ w₁ =ᴮ y.func i := inf_le_left.trans eq_of_eq_pair_left
  have hw2 : pair w₁ w₂ =ᴮ pair (y.func i) (z.func j) ⊓
      ((⨆ w, w ∈ᴮ x ⊓ pair w (z.func j) ∈ᴮ f ⊓ pair w (y.func i) ∈ᴮ g) ⊓ (y.bval i ⊓ z.bval j))
      ≤ w₂ =ᴮ z.func j := inf_le_left.trans eq_of_eq_pair_right
  have hsupr : pair w₁ w₂ =ᴮ pair (y.func i) (z.func j) ⊓
      ((⨆ w, w ∈ᴮ x ⊓ pair w (z.func j) ∈ᴮ f ⊓ pair w (y.func i) ∈ᴮ g) ⊓ (y.bval i ⊓ z.bval j))
      ≤ ⨆ w, w ∈ᴮ x ⊓ pair w (z.func j) ∈ᴮ f ⊓ pair w (y.func i) ∈ᴮ g :=
    inf_le_right.trans inf_le_left
  apply (le_inf hsupr le_rfl).trans
  apply (iSup_inf_eq _ _).le.trans
  apply iSup_le; intro w
  apply le_iSup_of_le w
  -- D = ((w ∈ x) ⊓ pair w (z.func j) ∈ f) ⊓ pair w (y.func i) ∈ g
  -- Need: D ⊓ ctx ≤ w ∈ x ⊓ pair w w₁ ∈ g ⊓ pair w w₂ ∈ f
  refine le_inf (le_inf ?_ ?_) ?_
  · -- w ∈ x
    exact inf_le_left.trans (inf_le_left.trans inf_le_left)
  · -- pair w w₁ ∈ g: w₁ =ᴮ y.func i, pair w (y.func i) ∈ g = inf_le_right on D
    exact bv_rw' (H := inf_le_right.trans hw1) (h_congr := B_ext_pair_mem_right)
      (H_new := inf_le_left.trans inf_le_right)
  · -- pair w w₂ ∈ f: w₂ =ᴮ z.func j, pair w (z.func j) ∈ f = inf_le_left.trans inf_le_right on D
    exact bv_rw' (H := inf_le_right.trans hw2) (h_congr := B_ext_pair_mem_right)
      (H_new := inf_le_left.trans (inf_le_left.trans inf_le_right))

-- src/bvm_extras.lean:1422
lemma mem_extend_surj_inj_iff {x y z f g : bSet 𝔹} {Γ : 𝔹}
    {H_surj : Γ ≤ is_surj x z f} {H_inj : Γ ≤ is_inj g}
    {w₁ w₂ : bSet 𝔹}
    {H_mem₁ : Γ ≤ w₁ ∈ᴮ y} {H_mem₂ : Γ ≤ w₂ ∈ᴮ z}
    (H_is_func'_f : Γ ≤ is_func' x z f) :
    Γ ≤ pair w₁ w₂ ∈ᴮ extend_surj_inj y H_surj H_inj ↔
      Γ ≤ ⨆ w, (w ∈ᴮ x ⊓ (pair w w₁ ∈ᴮ g) ⊓ (pair w w₂ ∈ᴮ f)) := by
  constructor
  · exact ex_witness_of_mem_extend_surj_inj H_is_func'_f
  · intro H_ex
    rw [mem_unfold] at H_mem₁ H_mem₂
    apply le_trans (le_inf (le_inf H_ex H_mem₁) H_mem₂)
    rw [inf_iSup_eq']; apply iSup_le; intro j
    rw [inf_iSup_eq', iSup_inf_eq']; apply iSup_le; intro i
    rw [iSup_inf_eq', iSup_inf_eq']; apply iSup_le; intro w
    have hw1yi : (w ∈ᴮ x ⊓ pair w w₁ ∈ᴮ g ⊓ pair w w₂ ∈ᴮ f ⊓ (y.bval i ⊓ w₁ =ᴮ y.func i)) ⊓
        (z.bval j ⊓ w₂ =ᴮ z.func j) ≤ w₁ =ᴮ y.func i :=
      inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hw2zj : (w ∈ᴮ x ⊓ pair w w₁ ∈ᴮ g ⊓ pair w w₂ ∈ᴮ f ⊓ (y.bval i ⊓ w₁ =ᴮ y.func i)) ⊓
        (z.bval j ⊓ w₂ =ᴮ z.func j) ≤ w₂ =ᴮ z.func j :=
      inf_le_right.trans inf_le_right
    have hmem_ij : (w ∈ᴮ x ⊓ pair w w₁ ∈ᴮ g ⊓ pair w w₂ ∈ᴮ f ⊓ (y.bval i ⊓ w₁ =ᴮ y.func i)) ⊓
        (z.bval j ⊓ w₂ =ᴮ z.func j) ≤
        pair (y.func i) (z.func j) ∈ᴮ extend_surj_inj y H_surj H_inj := by
      unfold extend_surj_inj; rw [mem_subset.mk_iff]
      apply le_iSup_of_le (i, j)
      simp only [bv_eq_refl, prod_func, prod_bval, top_inf_eq]
      have hDw : (w ∈ᴮ x ⊓ pair w w₁ ∈ᴮ g ⊓ pair w w₂ ∈ᴮ f ⊓ (y.bval i ⊓ w₁ =ᴮ y.func i)) ⊓
          (z.bval j ⊓ w₂ =ᴮ z.func j) ≤
          w ∈ᴮ x ⊓ pair w w₁ ∈ᴮ g ⊓ pair w w₂ ∈ᴮ f := inf_le_left.trans inf_le_left
      refine le_inf ?_ ?_
      · apply bv_use w
        refine le_inf (le_inf ?_ ?_) ?_
        · exact hDw.trans (inf_le_left.trans inf_le_left)
        · exact bv_rw' (H := bv_symm hw2zj) (h_congr := B_ext_pair_mem_right)
            (H_new := hDw.trans inf_le_right)
        · exact bv_rw' (H := bv_symm hw1yi) (h_congr := B_ext_pair_mem_right)
            (H_new := hDw.trans (inf_le_left.trans inf_le_right))
      · exact le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
          (inf_le_right.trans inf_le_left)
    exact subst_congr_mem_left' (bv_symm (pair_congr hw1yi hw2zj)) hmem_ij

-- src/bvm_extras.lean:1445
lemma extend_surj_inj_is_func {x y z f g : bSet 𝔹} {Γ : 𝔹}
    {H_surj : Γ ≤ is_surj x z f} {H_inj : Γ ≤ is_inj g}
    (H_f_is_func' : Γ ≤ is_func' x z f) (H_g_is_func' : Γ ≤ is_func' x y g) :
    Γ ≤ is_func (extend_surj_inj y H_surj H_inj) := by
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction, ← deduction]
  -- ctx = ((Γ ⊓ (pair w₁ v₁ ∈ extend_surj_inj ⊓ pair w₂ v₂ ∈ extend_surj_inj)) ⊓ w₁ = w₂)
  have H_gr₁ : (Γ ⊓ (pair w₁ v₁ ∈ᴮ extend_surj_inj y H_surj H_inj ⊓
      pair w₂ v₂ ∈ᴮ extend_surj_inj y H_surj H_inj)) ⊓ w₁ =ᴮ w₂ ≤
      ⨆ u, (u ∈ᴮ x ⊓ pair u w₁ ∈ᴮ g ⊓ pair u v₁ ∈ᴮ f) :=
    inf_le_left.trans (@ex_witness_of_mem_extend_surj_inj 𝔹 _ x y z f g
      (Γ ⊓ (pair w₁ v₁ ∈ᴮ extend_surj_inj y H_surj H_inj ⊓
             pair w₂ v₂ ∈ᴮ extend_surj_inj y H_surj H_inj))
      (le_trans inf_le_left H_surj) (le_trans inf_le_left H_inj)
      w₁ v₁ (le_trans inf_le_left H_f_is_func') (inf_le_right.trans inf_le_left))
  have H_gr₂ : (Γ ⊓ (pair w₁ v₁ ∈ᴮ extend_surj_inj y H_surj H_inj ⊓
      pair w₂ v₂ ∈ᴮ extend_surj_inj y H_surj H_inj)) ⊓ w₁ =ᴮ w₂ ≤
      ⨆ u, (u ∈ᴮ x ⊓ pair u w₂ ∈ᴮ g ⊓ pair u v₂ ∈ᴮ f) :=
    inf_le_left.trans (@ex_witness_of_mem_extend_surj_inj 𝔹 _ x y z f g
      (Γ ⊓ (pair w₁ v₁ ∈ᴮ extend_surj_inj y H_surj H_inj ⊓
             pair w₂ v₂ ∈ᴮ extend_surj_inj y H_surj H_inj))
      (le_trans inf_le_left H_surj) (le_trans inf_le_left H_inj)
      w₂ v₂ (le_trans inf_le_left H_f_is_func') (inf_le_right.trans inf_le_right))
  obtain ⟨u₁, Hu₁⟩ := exists_convert H_gr₁
    (B_ext_inf (B_ext_inf B_ext_mem_left B_ext_pair_mem_left) B_ext_pair_mem_left)
  obtain ⟨u₂, Hu₂⟩ := exists_convert H_gr₂
    (B_ext_inf (B_ext_inf B_ext_mem_left B_ext_pair_mem_left) B_ext_pair_mem_left)
  -- Hu₁ : ctx ≤ u₁ ∈ x ⊓ pair u₁ w₁ ∈ g ⊓ pair u₁ v₁ ∈ f
  -- Hu₂ : ctx ≤ u₂ ∈ x ⊓ pair u₂ w₂ ∈ g ⊓ pair u₂ v₂ ∈ f
  have hu₁g : _ ≤ pair u₁ w₁ ∈ᴮ g := Hu₁.trans (inf_le_left.trans inf_le_right)
  have hu₂g : _ ≤ pair u₂ w₂ ∈ᴮ g := Hu₂.trans (inf_le_left.trans inf_le_right)
  have hu₁f : _ ≤ pair u₁ v₁ ∈ᴮ f := Hu₁.trans inf_le_right
  have hu₂f : _ ≤ pair u₂ v₂ ∈ᴮ f := Hu₂.trans inf_le_right
  have hw₁w₂ : (Γ ⊓ (pair w₁ v₁ ∈ᴮ extend_surj_inj y H_surj H_inj ⊓
      pair w₂ v₂ ∈ᴮ extend_surj_inj y H_surj H_inj)) ⊓ w₁ =ᴮ w₂ ≤ w₁ =ᴮ w₂ := inf_le_right
  -- u₁ = u₂ via is_inj g
  have hu₁u₂ := eq_of_is_inj_of_eq
    (inf_le_left.trans (inf_le_left.trans H_inj) : _ ≤ is_inj g) hw₁w₂ hu₁g hu₂g
  -- v₁ = v₂ via is_func' f
  exact eq_of_is_func'_of_eq
    (inf_le_left.trans (inf_le_left.trans H_f_is_func') : _ ≤ is_func' x z f)
    hu₁u₂ hu₁f hu₂f

-- src/bvm_extras.lean:1457
lemma extend_surj_inj_is_total {x y z f g : bSet 𝔹} {Γ : 𝔹}
    {H_surj : Γ ≤ is_surj x z f} {H_inj : Γ ≤ is_inj g}
    (H_f_is_func' : Γ ≤ is_func' x z f) (H_g_is_func' : Γ ≤ is_func' x y g) :
    Γ ≤ is_total (image x y g) z (extend_surj_inj y H_surj H_inj) := by
  unfold is_total
  apply le_iInf; intro w₁; rw [← deduction]
  -- ctx₀ = Γ ⊓ w₁ ∈ image x y g
  -- From mem_image_iff: w₁ ∈ y and ⨆ b', b' ∈ x ⊓ pair b' w₁ ∈ g
  have Hw₁_mem_y : Γ ⊓ w₁ ∈ᴮ image x y g ≤ w₁ ∈ᴮ y :=
    mem_of_mem_subset (inf_le_left.trans image_subset) inf_le_right
  have Hw₁_iSup : Γ ⊓ w₁ ∈ᴮ image x y g ≤ ⨆ b', b' ∈ᴮ x ⊓ pair b' w₁ ∈ᴮ g :=
    (mem_image_iff.mp inf_le_right).2
  -- Extract b' ∈ x ⊓ pair b' w₁ ∈ g
  obtain ⟨b', Hb'⟩ := exists_convert Hw₁_iSup
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)
  -- Hb' : ctx₀ ≤ b' ∈ x ⊓ pair b' w₁ ∈ g
  -- Get b ∈ z ⊓ pair b' b ∈ f from is_total H_f_is_func' at b'
  have H_tot_f : Γ ⊓ w₁ ∈ᴮ image x y g ≤ ⨆ b, b ∈ᴮ z ⊓ pair b' b ∈ᴮ f :=
    le_trans (le_inf (inf_le_left.trans (le_trans (is_total_of_is_func' H_f_is_func')
      (iInf_le _ b'))) (Hb'.trans inf_le_left)) bv_imp_elim
  obtain ⟨b, Hb⟩ := exists_convert H_tot_f
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  -- Hb : ctx₀ ≤ b ∈ z ⊓ pair b' b ∈ f
  apply le_iSup_of_le b
  refine le_inf (Hb.trans inf_le_left) ?_
  -- pair w₁ b ∈ extend_surj_inj: use mem_extend_surj_inj_iff.mpr with witness b'
  apply (mem_extend_surj_inj_iff (H_surj := inf_le_left.trans H_surj)
      (H_inj := inf_le_left.trans H_inj)
      (H_mem₁ := Hw₁_mem_y)
      (H_mem₂ := Hb.trans inf_le_left)
      (H_is_func'_f := inf_le_left.trans H_f_is_func')).mpr
  apply le_iSup_of_le b'
  refine le_inf (le_inf (Hb'.trans inf_le_left) ?_) (Hb.trans inf_le_right)
  -- pair b' w₁ ∈ g: from Hb'.trans inf_le_right
  exact Hb'.trans inf_le_right

-- src/bvm_extras.lean:1472
lemma extend_surj_inj_is_surj {x y z f g : bSet 𝔹} {Γ : 𝔹}
    {H_surj : Γ ≤ is_surj x z f} {H_inj : Γ ≤ is_inj g}
    (H_f_is_func' : Γ ≤ is_func' x z f) (H_g_is_func' : Γ ≤ is_func' x y g) :
    Γ ≤ is_surj (image x y g) z (extend_surj_inj y H_surj H_inj) := by
  unfold is_surj
  apply le_iInf; intro b'; rw [← deduction]
  -- ctx₀ = Γ ⊓ b' ∈ z
  -- Use H_surj to get b ∈ x ⊓ pair b b' ∈ f
  have H_surj_b' : Γ ⊓ b' ∈ᴮ z ≤ ⨆ b, b ∈ᴮ x ⊓ pair b b' ∈ᴮ f :=
    le_trans (le_inf (inf_le_left.trans (le_trans H_surj (iInf_le _ b'))) inf_le_right) bv_imp_elim
  obtain ⟨b, Hb⟩ := exists_convert H_surj_b'
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)
  -- Hb : ctx₀ ≤ b ∈ x ⊓ pair b b' ∈ f
  -- Use is_total H_g_is_func' at b to get w₂ ∈ y ⊓ pair b w₂ ∈ g
  have H_tot_g : Γ ⊓ b' ∈ᴮ z ≤ ⨆ w₂, w₂ ∈ᴮ y ⊓ pair b w₂ ∈ᴮ g :=
    le_trans (le_inf (inf_le_left.trans (le_trans (is_total_of_is_func' H_g_is_func')
      (iInf_le _ b))) (Hb.trans inf_le_left)) bv_imp_elim
  obtain ⟨w₂, Hw₂⟩ := exists_convert H_tot_g
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  -- Hw₂ : ctx₀ ≤ w₂ ∈ y ⊓ pair b w₂ ∈ g
  -- Provide w₂ as output
  apply le_iSup_of_le w₂
  refine le_inf ?_ ?_
  · -- w₂ ∈ image x y g: use mem_image
    exact mem_image (Hw₂.trans inf_le_right) (Hb.trans inf_le_left) (Hw₂.trans inf_le_left)
  · -- pair w₂ b' ∈ extend_surj_inj: use mem_extend_surj_inj_iff.mpr with witness b
    apply (mem_extend_surj_inj_iff (H_surj := inf_le_left.trans H_surj)
        (H_inj := inf_le_left.trans H_inj)
        (H_mem₁ := Hw₂.trans inf_le_left)
        (H_mem₂ := inf_le_right)
        (H_is_func'_f := inf_le_left.trans H_f_is_func')).mpr
    apply le_iSup_of_le b
    exact le_inf (le_inf (Hb.trans inf_le_left) (Hw₂.trans inf_le_right)) (Hb.trans inf_le_right)

-- src/bvm_extras.lean:1486
-- (locally: ≺ means (larger_than x y)ᶜ, ≼ means injects_into x y)
lemma bSet_lt_of_lt_of_le {x y z : bSet 𝔹} {Γ : 𝔹}
    (H₁ : Γ ≤ (larger_than x y)ᶜ) (H₂ : Γ ≤ injects_into y z) :
    Γ ≤ (larger_than x z)ᶜ := by
  -- Convert ᶜ to implication: Γ ≤ aᶜ ↔ Γ ⊓ a ≤ ⊥
  simp only [← imp_bot]; rw [← deduction]
  -- Goal: Γ ⊓ larger_than x z ≤ ⊥
  -- H₁ : Γ ≤ (larger_than x y)ᶜ, convert to: Γ ⊓ larger_than x y ≤ ⊥
  have H₁' : Γ ⊓ larger_than x y ≤ ⊥ := by
    simp only [← imp_bot] at H₁; rwa [← deduction] at H₁
  -- Strategy: Γ ⊓ larger_than x z ≤ Γ ⊓ larger_than x y (lift surjection along injection)
  apply le_trans _ H₁'
  apply le_inf inf_le_left
  -- Goal: Γ ⊓ larger_than x z ≤ larger_than x y
  simp only [larger_than, injects_into] at *
  -- Goal: Γ ⊓ (⨆ S, ⨆ f, S ⊆ x ⊓ is_func' S z f ⊓ is_surj S z f) ≤ ⨆ S', ⨆ f', S' ⊆ x ⊓ is_func' S' y f' ⊓ is_surj S' y f'
  -- H₂ : Γ ≤ ⨆ g, is_func' y z g ⊓ is_inj g
  -- combine
  apply le_trans (le_inf inf_le_right (inf_le_left.trans H₂))
  -- (⨆ S, ⨆ f, ...) ⊓ (⨆ g, is_func' y z g ⊓ is_inj g) ≤ ⨆ S', ⨆ f', ...
  rw [iSup_inf_eq']; simp_rw [inf_iSup_eq']; apply iSup_le; intro S; apply iSup_le; intro g
  simp_rw [iSup_inf_eq']; apply iSup_le; intro f
  -- ctx = ((S ⊆ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓ (is_func' y z g ⊓ is_inj g))
  have H_func_f : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' y z g ⊓ is_inj g) ≤ is_func' S z f :=
    inf_le_left.trans (inf_le_left.trans inf_le_right)
  have H_surj_f : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' y z g ⊓ is_inj g) ≤ is_surj S z f :=
    inf_le_left.trans inf_le_right
  have H_sub_x : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' y z g ⊓ is_inj g) ≤ S ⊆ᴮ x :=
    inf_le_left.trans (inf_le_left.trans inf_le_left)
  have H_inj_g : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' y z g ⊓ is_inj g) ≤ is_inj g :=
    inf_le_right.trans inf_le_right
  have H_func_g : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' y z g ⊓ is_inj g) ≤ is_func' y z g :=
    inf_le_right.trans inf_le_left
  apply le_iSup_of_le (subset.mk (fun i : S.type =>
    ⨆ b, b ∈ᴮ y ⊓ ⨆ c, c ∈ᴮ z ⊓ pair (S.func i) c ∈ᴮ f ⊓ pair b c ∈ᴮ g))
  apply le_iSup_of_le (lift_surj_inj y H_surj_f H_inj_g)
  refine le_inf (le_inf (subset_trans' subset.mk_subset H_sub_x) (le_inf ?_ ?_)) ?_
  · exact lift_surj_inj_is_func H_func_f
  · exact lift_surj_inj_is_total H_surj_f H_inj_g H_func_f
  · exact lift_surj_inj_is_surj H_surj_f H_inj_g H_func_f H_func_g

-- src/bvm_extras.lean:1500
lemma bSet_lt_of_le_of_lt {x y z : bSet 𝔹} {Γ : 𝔹}
    (H₁ : Γ ≤ injects_into x y) (H₂ : Γ ≤ (larger_than y z)ᶜ) :
    Γ ≤ (larger_than x z)ᶜ := by
  simp only [← imp_bot]; rw [← deduction]
  -- Goal: Γ ⊓ larger_than x z ≤ ⊥
  have H₂' : Γ ⊓ larger_than y z ≤ ⊥ := by
    simp only [← imp_bot] at H₂; rwa [← deduction] at H₂
  -- Strategy: Γ ⊓ larger_than x z ≤ Γ ⊓ larger_than y z (extending surjection along injection)
  apply le_trans _ H₂'
  apply le_inf inf_le_left
  -- Goal: Γ ⊓ larger_than x z ≤ larger_than y z
  simp only [larger_than, injects_into] at *
  -- H₁ : Γ ≤ ⨆ g, is_func' x y g ⊓ is_inj g
  apply le_trans (le_inf inf_le_right (inf_le_left.trans H₁))
  -- (⨆ S, ⨆ f, ...) ⊓ (⨆ g, is_func' x y g ⊓ is_inj g) ≤ ⨆ S', ⨆ f', ...
  rw [iSup_inf_eq']; simp_rw [inf_iSup_eq']; apply iSup_le; intro S; apply iSup_le; intro g
  simp_rw [iSup_inf_eq']; apply iSup_le; intro f
  -- ctx = ((S ⊆ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓ (is_func' x y g ⊓ is_inj g))
  have H_func_f : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' x y g ⊓ is_inj g) ≤ is_func' S z f :=
    inf_le_left.trans (inf_le_left.trans inf_le_right)
  have H_surj_f : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' x y g ⊓ is_inj g) ≤ is_surj S z f :=
    inf_le_left.trans inf_le_right
  have H_sub_x : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' x y g ⊓ is_inj g) ≤ S ⊆ᴮ x :=
    inf_le_left.trans (inf_le_left.trans inf_le_left)
  have H_inj_g : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' x y g ⊓ is_inj g) ≤ is_inj g :=
    inf_le_right.trans inf_le_right
  have H_func_g_x : (S ⊆ᴮ x ⊓ is_func' S z f ⊓ is_surj S z f) ⊓
      (is_func' x y g ⊓ is_inj g) ≤ is_func' x y g :=
    inf_le_right.trans inf_le_left
  -- is_func' S y g from is_func' x y g and S ⊆ x
  have H_func_g_S := is_func'_subset_of_is_func' H_func_g_x H_sub_x
  apply le_iSup_of_le (image S y g)
  apply le_iSup_of_le (extend_surj_inj y H_surj_f H_inj_g)
  refine le_inf (le_inf subset.mk_subset (le_inf ?_ ?_)) ?_
  · exact extend_surj_inj_is_func H_func_f H_func_g_S
  · exact extend_surj_inj_is_total H_func_f H_func_g_S
  · exact extend_surj_inj_is_surj H_func_f H_func_g_S

-- ============================================================
-- src/bvm_extras.lean:1513-1604: is_func'_comp section
-- ============================================================

-- src/bvm_extras.lean:1518
def is_func'_comp {x y z f g : bSet 𝔹} {Γ : 𝔹}
    (_Hf_func : Γ ≤ is_func' x y f) (_Hg_func : Γ ≤ is_func' y z g) : bSet 𝔹 :=
  subset.mk (fun pr : (prod x z).type =>
    ⨆ b, b ∈ᴮ y ⊓ pair (x.func pr.1) b ∈ᴮ f ⊓ pair b (z.func pr.2) ∈ᴮ g)

-- src/bvm_extras.lean:1521
lemma mem_is_func'_comp_iff {x y z f g : bSet 𝔹} {Γ : 𝔹}
    (Hf_func : Γ ≤ is_func' x y f) (Hg_func : Γ ≤ is_func' y z g) {Γ' : 𝔹} {a c : bSet 𝔹} :
    Γ' ≤ pair a c ∈ᴮ is_func'_comp Hf_func Hg_func ↔
      Γ' ≤ a ∈ᴮ x ∧ Γ' ≤ c ∈ᴮ z ∧ Γ' ≤ ⨆ b, b ∈ᴮ y ⊓ (pair a b ∈ᴮ f ⊓ pair b c ∈ᴮ g) := by
  simp only [is_func'_comp]
  constructor
  · intro H
    -- Forward: pair a c ∈ is_func'_comp → a ∈ x ∧ c ∈ z ∧ ⨆ b, ...
    -- First, a ∈ x and c ∈ z from subset.mk_subset
    have H_ac_prod : Γ' ≤ pair a c ∈ᴮ prod x z :=
      mem_of_mem_subset subset.mk_subset H
    refine ⟨(mem_prod_iff.mp H_ac_prod).1, (mem_prod_iff.mp H_ac_prod).2, ?_⟩
    -- For the iSup: use mem_subset.mk_iff to extract the index
    have H_iSup := mem_subset.mk_iff.mp H
    -- H_iSup : Γ' ≤ ⨆ pr, pair a c =ᴮ (prod x z).func pr ⊓ (φ pr ⊓ (prod x z).bval pr)
    -- carry-context: extract pr = (i, k)
    apply le_trans (le_inf H_iSup le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro ⟨i, k⟩
    simp only [prod_func, prod_bval]
    -- ctx_ik = (pair a c =ᴮ pair (x.func i) (z.func k) ⊓ (φ ik ⊓ (x.bval i ⊓ z.bval k))) ⊓ Γ'
    -- ctx_ik structure: pair_eq ⊓ ((phi ⊓ bvals)) ⊓ Γ'
    have H_eq : (pair a c =ᴮ pair (x.func i) (z.func k) ⊓
        ((⨆ b, b ∈ᴮ y ⊓ pair (x.func i) b ∈ᴮ f ⊓ pair b (z.func k) ∈ᴮ g) ⊓
         (x.bval i ⊓ z.bval k))) ⊓ Γ' ≤
        pair a c =ᴮ pair (x.func i) (z.func k) :=
      inf_le_left.trans inf_le_left
    have H_phi : (pair a c =ᴮ pair (x.func i) (z.func k) ⊓
        ((⨆ b, b ∈ᴮ y ⊓ pair (x.func i) b ∈ᴮ f ⊓ pair b (z.func k) ∈ᴮ g) ⊓
         (x.bval i ⊓ z.bval k))) ⊓ Γ' ≤
        ⨆ b, b ∈ᴮ y ⊓ pair (x.func i) b ∈ᴮ f ⊓ pair b (z.func k) ∈ᴮ g :=
      inf_le_left.trans (inf_le_right.trans inf_le_left)
    -- From the pair equality, get component equalities
    have ⟨H_a_i, H_c_k⟩ := (pair_eq_pair_iff.mp H_eq)
    -- Extract b via carry-context from φ
    apply le_trans (le_inf H_phi le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro b
    -- ctx_b = ((b ∈ y ⊓ pair (x.func i) b ∈ f) ⊓ pair b (z.func k) ∈ g) ⊓ ctx_ik
    apply le_iSup_of_le b
    -- Need: ctx_b ≤ b ∈ y ⊓ (pair a b ∈ f ⊓ pair b c ∈ g)
    refine le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) (le_inf ?_ ?_)
    · -- pair a b ∈ f from pair (x.func i) b ∈ f and a =ᴮ x.func i
      -- pair (x.func i) b ∈ f : inf_le_left ∘ inf_le_left ∘ inf_le_right
      -- H_a_i : ctx_ik ≤ a =ᴮ x.func i, wrapped with inf_le_right.trans
      exact bv_rw' (H := inf_le_right.trans H_a_i) (ϕ := fun z => pair z b ∈ᴮ f)
        (h_congr := B_ext_pair_mem_left)
        (H_new := inf_le_left.trans (inf_le_left.trans inf_le_right))
    · -- pair b c ∈ g from pair b (z.func k) ∈ g and c =ᴮ z.func k
      exact bv_rw' (H := inf_le_right.trans H_c_k) (ϕ := fun w => pair b w ∈ᴮ g)
        (h_congr := B_ext_pair_mem_right)
        (H_new := inf_le_left.trans inf_le_right)
  · intro ⟨Ha, Hc, Hb⟩
    -- Backward: a ∈ x ∧ c ∈ z ∧ ⨆ b, ... → pair a c ∈ is_func'_comp
    rw [mem_subset.mk_iff]
    simp only [prod_func, prod_bval]
    -- Need: ⨆ (i,k), pair a c =ᴮ pair (x.func i) (z.func k) ⊓
    --       ((⨆ b, ...) ⊓ (x.bval i ⊓ z.bval k))
    -- Extract i from a ∈ x via carry-context
    have Ha_iSup : Γ' ≤ ⨆ i : x.type, x.bval i ⊓ a =ᴮ x.func i := by
      rw [← mem_unfold]; exact Ha
    have Hc_iSup : Γ' ≤ ⨆ k : z.type, z.bval k ⊓ c =ᴮ z.func k := by
      rw [← mem_unfold]; exact Hc
    -- Extract i from Ha_iSup
    apply le_trans (le_inf Ha_iSup le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro i
    -- ctx_i = (x.bval i ⊓ a =ᴮ x.func i) ⊓ Γ'
    -- Extract k from Hc_iSup
    apply le_trans (le_inf (inf_le_right.trans Hc_iSup) le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro k
    -- ctx_k = (z.bval k ⊓ c =ᴮ z.func k) ⊓ ((x.bval i ⊓ a =ᴮ x.func i) ⊓ Γ')
    -- Extract b from Hb
    apply le_trans (le_inf (inf_le_right.trans (inf_le_right.trans Hb)) le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro b
    -- ctx_b = (b ∈ y ⊓ (pair a b ∈ f ⊓ pair b c ∈ g)) ⊓ ctx_k
    -- Provide witness (i, k)
    apply le_iSup_of_le (i, k)
    simp only [prod_func, prod_bval]
    -- Context structure:
    -- ctx_b = (b ∈ y ⊓ (pair a b ∈ f ⊓ pair b c ∈ g)) ⊓
    --         ((z.bval k ⊓ c =ᴮ z.func k) ⊓
    --          ((x.bval i ⊓ a =ᴮ x.func i) ⊓ Γ'))
    -- H_a_i: a =ᴮ x.func i via: ctx_b → ctx_k → ctx_i → (x.bval i ⊓ a =ᴮ x.func i) → a =ᴮ x.func i
    -- path: inf_le_right ∘ inf_le_right ∘ inf_le_left ∘ inf_le_right
    -- H_c_k: c =ᴮ z.func k via: ctx_b → ctx_k → (z.bval k ⊓ c =ᴮ z.func k) → c =ᴮ z.func k
    -- path: inf_le_right ∘ inf_le_left ∘ inf_le_right
    refine le_inf (pair_congr
        (show _ ≤ a =ᴮ x.func i from
          inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
        (show _ ≤ c =ᴮ z.func k from
          inf_le_right.trans (inf_le_left.trans inf_le_right)))
      (le_inf ?_ ?_)
    · -- ⨆ b', b' ∈ y ⊓ pair (x.func i) b' ∈ f ⊓ pair b' (z.func k) ∈ g
      apply le_iSup_of_le b
      -- Need: ctx_b ≤ (b ∈ y ⊓ pair (x.func i) b ∈ f) ⊓ pair b (z.func k) ∈ g
      -- ctx_b structure: (b ∈ y ⊓ (pair a b ∈ f ⊓ pair b c ∈ g)) ⊓ ctx_k
      -- b ∈ y: inf_le_left ∘ inf_le_left
      -- pair a b ∈ f: inf_le_left ∘ inf_le_right ∘ inf_le_left
      -- pair b c ∈ g: inf_le_left ∘ inf_le_right ∘ inf_le_right
      refine le_inf (le_inf (inf_le_left.trans inf_le_left) ?_) ?_
      · -- pair (x.func i) b ∈ f from pair a b ∈ f and a =ᴮ x.func i
        exact bv_rw'
          (H := bv_symm (show _ ≤ a =ᴮ x.func i from
            inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))))
          (ϕ := fun z => pair z b ∈ᴮ f) (h_congr := B_ext_pair_mem_left)
          (H_new := inf_le_left.trans (inf_le_right.trans inf_le_left))
      · -- pair b (z.func k) ∈ g from pair b c ∈ g and c =ᴮ z.func k
        exact bv_rw'
          (H := bv_symm (show _ ≤ c =ᴮ z.func k from
            inf_le_right.trans (inf_le_left.trans inf_le_right)))
          (ϕ := fun w => pair b w ∈ᴮ g) (h_congr := B_ext_pair_mem_right)
          (H_new := inf_le_left.trans (inf_le_right.trans inf_le_right))
    · -- x.bval i ⊓ z.bval k
      -- x.bval i: ctx_b → ctx_k → ctx_i → (x.bval i ⊓ a =ᴮ x.func i) → x.bval i
      -- path: inf_le_right ∘ inf_le_right ∘ inf_le_left ∘ inf_le_left
      -- z.bval k: ctx_b → ctx_k → (z.bval k ⊓ c =ᴮ z.func k) → z.bval k
      -- path: inf_le_right ∘ inf_le_left ∘ inf_le_left
      exact le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)))
                   (inf_le_right.trans (inf_le_left.trans inf_le_left))

-- src/bvm_extras.lean:1554
lemma is_func'_comp_is_func {x y z f g : bSet 𝔹} {Γ : 𝔹}
    (Hf_func : Γ ≤ is_func' x y f) (Hg_func : Γ ≤ is_func' y z g) :
    Γ ≤ is_func (is_func'_comp Hf_func Hg_func) := by
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction, ← deduction]
  -- ctx = (Γ ⊓ (pair w₁ v₁ ∈ comp ⊓ pair w₂ v₂ ∈ comp)) ⊓ w₁ =ᴮ w₂
  have H_mem₁ := (mem_is_func'_comp_iff Hf_func Hg_func).mp
    (show (Γ ⊓ (pair w₁ v₁ ∈ᴮ is_func'_comp Hf_func Hg_func ⊓
                pair w₂ v₂ ∈ᴮ is_func'_comp Hf_func Hg_func)) ⊓ w₁ =ᴮ w₂ ≤
         pair w₁ v₁ ∈ᴮ is_func'_comp Hf_func Hg_func from
      inf_le_left.trans (inf_le_right.trans inf_le_left))
  have H_mem₂ := (mem_is_func'_comp_iff Hf_func Hg_func).mp
    (show (Γ ⊓ (pair w₁ v₁ ∈ᴮ is_func'_comp Hf_func Hg_func ⊓
                pair w₂ v₂ ∈ᴮ is_func'_comp Hf_func Hg_func)) ⊓ w₁ =ᴮ w₂ ≤
         pair w₂ v₂ ∈ᴮ is_func'_comp Hf_func Hg_func from
      inf_le_left.trans (inf_le_right.trans inf_le_right))
  -- H_mem₁ : ctx ≤ w₁ ∈ x ∧ ctx ≤ v₁ ∈ z ∧ ctx ≤ ⨆ b, b ∈ y ⊓ (pair w₁ b ∈ f ⊓ pair b v₁ ∈ g)
  -- Extract b₁ from H_mem₁.2.2
  -- ⨆ b, b ∈ y ⊓ (pair w₁ b ∈ f ⊓ pair b v₁ ∈ g)
  -- B_ext: fun b => b ∈ y ⊓ (pair w₁ b ∈ f ⊓ pair b v₁ ∈ g)
  obtain ⟨b₁, Hb₁⟩ := exists_convert H_mem₁.2.2
    (B_ext_inf B_ext_mem_left (B_ext_inf B_ext_pair_mem_right B_ext_pair_mem_left))
  obtain ⟨b₂, Hb₂⟩ := exists_convert H_mem₂.2.2
    (B_ext_inf B_ext_mem_left (B_ext_inf B_ext_pair_mem_right B_ext_pair_mem_left))
  -- Hb₁ : ctx ≤ b₁ ∈ y ⊓ (pair w₁ b₁ ∈ f ⊓ pair b₁ v₁ ∈ g)
  -- Hb₂ : ctx ≤ b₂ ∈ y ⊓ (pair w₂ b₂ ∈ f ⊓ pair b₂ v₂ ∈ g)
  -- b₁ = b₂ via is_func' f: pair w₁ b₁ ∈ f, pair w₂ b₂ ∈ f, w₁ =ᴮ w₂
  have hb₁b₂ := eq_of_is_func'_of_eq (inf_le_left.trans (inf_le_left.trans Hf_func))
    inf_le_right
    (Hb₁.trans (inf_le_right.trans inf_le_left))
    (Hb₂.trans (inf_le_right.trans inf_le_left))
  -- v₁ = v₂ via is_func' g: pair b₁ v₁ ∈ g, pair b₂ v₂ ∈ g, b₁ =ᴮ b₂
  exact eq_of_is_func'_of_eq (inf_le_left.trans (inf_le_left.trans Hg_func))
    hb₁b₂
    (Hb₁.trans (inf_le_right.trans inf_le_right))
    (Hb₂.trans (inf_le_right.trans inf_le_right))

-- src/bvm_extras.lean:1565
lemma is_func'_comp_is_total {x y z f g : bSet 𝔹} {Γ : 𝔹}
    (Hf_func : Γ ≤ is_func' x y f) (Hg_func : Γ ≤ is_func' y z g) :
    Γ ≤ is_total x z (is_func'_comp Hf_func Hg_func) := by
  unfold is_total
  apply le_iInf; intro a; rw [← deduction]
  -- ctx₀ = Γ ⊓ a ∈ x
  -- Step 1: get b ∈ y ⊓ pair a b ∈ f from is_total Hf_func at a
  have H_tot_f : Γ ⊓ a ∈ᴮ x ≤ ⨆ b, b ∈ᴮ y ⊓ pair a b ∈ᴮ f :=
    le_trans (le_inf (inf_le_left.trans (le_trans (is_total_of_is_func' Hf_func)
      (iInf_le _ a))) inf_le_right) bv_imp_elim
  obtain ⟨b, Hb⟩ := exists_convert H_tot_f
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  -- Hb : ctx₀ ≤ b ∈ y ⊓ pair a b ∈ f
  -- Step 2: get c ∈ z ⊓ pair b c ∈ g from is_total Hg_func at b
  have H_tot_g : Γ ⊓ a ∈ᴮ x ≤ ⨆ c, c ∈ᴮ z ⊓ pair b c ∈ᴮ g :=
    le_trans (le_inf (inf_le_left.trans (le_trans (is_total_of_is_func' Hg_func)
      (iInf_le _ b))) (Hb.trans inf_le_left)) bv_imp_elim
  obtain ⟨c, Hc⟩ := exists_convert H_tot_g
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  -- Hc : ctx₀ ≤ c ∈ z ⊓ pair b c ∈ g
  -- Provide c as witness: pair a c ∈ comp
  apply le_iSup_of_le c
  refine le_inf (Hc.trans inf_le_left) ?_
  -- pair a c ∈ comp via mem_is_func'_comp_iff.mpr
  apply (mem_is_func'_comp_iff Hf_func Hg_func).mpr
  refine ⟨inf_le_right, Hc.trans inf_le_left, ?_⟩
  apply le_iSup_of_le b
  exact le_inf (Hb.trans inf_le_left) (le_inf (Hb.trans inf_le_right) (Hc.trans inf_le_right))

-- src/bvm_extras.lean:1576
lemma is_func'_comp_is_func' {x y z f g : bSet 𝔹} {Γ : 𝔹}
    (Hf_func : Γ ≤ is_func' x y f) (Hg_func : Γ ≤ is_func' y z g) :
    Γ ≤ is_func' x z (is_func'_comp Hf_func Hg_func) :=
  le_inf (is_func'_comp_is_func Hf_func Hg_func) (is_func'_comp_is_total Hf_func Hg_func)

-- src/bvm_extras.lean:1583
lemma is_func'_comp_inj {x y z f g : bSet 𝔹} {Γ : 𝔹}
    (Hf_func : Γ ≤ is_func' x y f) (Hg_func : Γ ≤ is_func' y z g)
    (Hf_inj : Γ ≤ is_inj f) (Hg_inj : Γ ≤ is_inj g) :
    Γ ≤ is_inj (is_func'_comp Hf_func Hg_func) := by
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction]
  -- ctx = Γ ⊓ (pair w₁ v₁ ∈ comp ⊓ pair w₂ v₂ ∈ comp ⊓ v₁ =ᴮ v₂)
  have H_mem₁ := (mem_is_func'_comp_iff Hf_func Hg_func).mp
    (show Γ ⊓ (pair w₁ v₁ ∈ᴮ is_func'_comp Hf_func Hg_func ⊓
               pair w₂ v₂ ∈ᴮ is_func'_comp Hf_func Hg_func ⊓ v₁ =ᴮ v₂) ≤
         pair w₁ v₁ ∈ᴮ is_func'_comp Hf_func Hg_func from
      inf_le_right.trans (inf_le_left.trans inf_le_left))
  have H_mem₂ := (mem_is_func'_comp_iff Hf_func Hg_func).mp
    (show Γ ⊓ (pair w₁ v₁ ∈ᴮ is_func'_comp Hf_func Hg_func ⊓
               pair w₂ v₂ ∈ᴮ is_func'_comp Hf_func Hg_func ⊓ v₁ =ᴮ v₂) ≤
         pair w₂ v₂ ∈ᴮ is_func'_comp Hf_func Hg_func from
      inf_le_right.trans (inf_le_left.trans inf_le_right))
  -- Extract b₁ from H_mem₁.2.2
  obtain ⟨b₁, Hb₁⟩ := exists_convert H_mem₁.2.2
    (B_ext_inf B_ext_mem_left (B_ext_inf B_ext_pair_mem_right B_ext_pair_mem_left))
  obtain ⟨b₂, Hb₂⟩ := exists_convert H_mem₂.2.2
    (B_ext_inf B_ext_mem_left (B_ext_inf B_ext_pair_mem_right B_ext_pair_mem_left))
  -- Hb₁ : ctx ≤ b₁ ∈ y ⊓ (pair w₁ b₁ ∈ f ⊓ pair b₁ v₁ ∈ g)
  -- Hb₂ : ctx ≤ b₂ ∈ y ⊓ (pair w₂ b₂ ∈ f ⊓ pair b₂ v₂ ∈ g)
  -- v₁ =ᴮ v₂: from ctx = Γ ⊓ ((pair w₁ v₁ ∈ comp ⊓ pair w₂ v₂ ∈ comp) ⊓ v₁ =ᴮ v₂)
  -- inf_le_right gives (pair.. ⊓ pair..) ⊓ v₁ =ᴮ v₂, inf_le_right gives v₁ =ᴮ v₂
  -- b₁ = b₂ via is_inj g: pair b₁ v₁ ∈ g, pair b₂ v₂ ∈ g, v₁ =ᴮ v₂
  have hb₁b₂ := eq_of_is_inj_of_eq (inf_le_left.trans Hg_inj)
    (inf_le_right.trans inf_le_right)
    (Hb₁.trans (inf_le_right.trans inf_le_right))
    (Hb₂.trans (inf_le_right.trans inf_le_right))
  -- w₁ = w₂ via is_inj f: pair w₁ b₁ ∈ f, pair w₂ b₂ ∈ f, b₁ =ᴮ b₂
  exact eq_of_is_inj_of_eq (inf_le_left.trans Hf_inj)
    hb₁b₂
    (Hb₁.trans (inf_le_right.trans inf_le_left))
    (Hb₂.trans (inf_le_right.trans inf_le_left))

-- src/bvm_extras.lean:1594
lemma is_func'_comp_surj {x y z f g : bSet 𝔹} {Γ : 𝔹}
    (Hf_func : Γ ≤ is_func' x y f) (Hg_func : Γ ≤ is_func' y z g)
    (H₁ : Γ ≤ is_surj x y f) (H₂ : Γ ≤ is_surj y z g) :
    Γ ≤ is_surj x z (is_func'_comp Hf_func Hg_func) := by
  unfold is_surj
  apply le_iInf; intro wz; rw [← deduction]
  -- ctx₀ = Γ ⊓ wz ∈ z
  -- Step 1: get wy ∈ y ⊓ pair wy wz ∈ g from H₂ at wz
  have H_surj_g : Γ ⊓ wz ∈ᴮ z ≤ ⨆ wy, wy ∈ᴮ y ⊓ pair wy wz ∈ᴮ g :=
    le_trans (le_inf (inf_le_left.trans (le_trans H₂ (iInf_le _ wz))) inf_le_right) bv_imp_elim
  obtain ⟨wy, Hwy⟩ := exists_convert H_surj_g
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)
  -- Hwy : ctx₀ ≤ wy ∈ y ⊓ pair wy wz ∈ g
  -- Step 2: get wx ∈ x ⊓ pair wx wy ∈ f from H₁ at wy
  have H_surj_f : Γ ⊓ wz ∈ᴮ z ≤ ⨆ wx, wx ∈ᴮ x ⊓ pair wx wy ∈ᴮ f :=
    le_trans (le_inf (inf_le_left.trans (le_trans H₁ (iInf_le _ wy))) (Hwy.trans inf_le_left)) bv_imp_elim
  obtain ⟨wx, Hwx⟩ := exists_convert H_surj_f
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)
  -- Hwx : ctx₀ ≤ wx ∈ x ⊓ pair wx wy ∈ f
  -- Provide wx as witness
  apply le_iSup_of_le wx
  refine le_inf (Hwx.trans inf_le_left) ?_
  -- pair wx wz ∈ comp via mem_is_func'_comp_iff.mpr
  apply (mem_is_func'_comp_iff Hf_func Hg_func).mpr
  refine ⟨Hwx.trans inf_le_left, inf_le_right, ?_⟩
  apply le_iSup_of_le wy
  exact le_inf (Hwy.trans inf_le_left) (le_inf (Hwx.trans inf_le_right) (Hwy.trans inf_le_right))

-- src/bvm_extras.lean:1606
def function_comp {𝔹' : Type u} [NontrivialCompleteBooleanAlgebra 𝔹'] {Γ' : 𝔹'} {x y z f g : bSet 𝔹'}
    (H₁ : Γ' ≤ is_function x y f) (H₂ : Γ' ≤ is_function y z g) : bSet 𝔹' :=
  is_func'_comp (is_func'_of_is_function H₁) (is_func'_of_is_function H₂)

-- src/bvm_extras.lean:1609
lemma function_comp_is_function {𝔹' : Type u} [NontrivialCompleteBooleanAlgebra 𝔹'] {Γ' : 𝔹'} {x y z f g : bSet 𝔹'}
    {H₁ : Γ' ≤ is_function x y f} {H₂ : Γ' ≤ is_function y z g} :
    Γ' ≤ is_function x z (function_comp H₁ H₂) :=
  le_inf (is_func'_comp_is_func' _ _) subset.mk_subset

-- src/bvm_extras.lean:1616
def injective_function_comp {𝔹' : Type u} [NontrivialCompleteBooleanAlgebra 𝔹'] {Γ' : 𝔹'} {x y z f g : bSet 𝔹'}
    (H₁ : Γ' ≤ is_injective_function x y f) (H₂ : Γ' ≤ is_injective_function y z g) : bSet 𝔹' :=
  is_func'_comp (is_func'_of_is_injective_function H₁) (is_func'_of_is_injective_function H₂)

-- src/bvm_extras.lean:1619
lemma injective_function_comp_is_injective_function {𝔹' : Type u} [NontrivialCompleteBooleanAlgebra 𝔹'] {Γ' : 𝔹'} {x y z f g : bSet 𝔹'}
    {H₁ : Γ' ≤ is_injective_function x y f} {H₂ : Γ' ≤ is_injective_function y z g} :
    Γ' ≤ is_injective_function x z (injective_function_comp H₁ H₂) :=
  le_inf (function_comp_is_function (H₁ := H₁.trans inf_le_left) (H₂ := H₂.trans inf_le_left))
         (is_func'_comp_inj _ _ (H₁.trans inf_le_right) (H₂.trans inf_le_right))

-- src/bvm_extras.lean:1625
lemma injective_function_comp_is_function {𝔹' : Type u} [NontrivialCompleteBooleanAlgebra 𝔹'] {Γ' : 𝔹'} {x y z f g : bSet 𝔹'}
    {H₁ : Γ' ≤ is_injective_function x y f} {H₂ : Γ' ≤ is_injective_function y z g} :
    Γ' ≤ is_function x z (injective_function_comp H₁ H₂) :=
  injective_function_comp_is_injective_function.trans inf_le_left

-- src/bvm_extras.lean:1628
lemma injects_into_trans {x y z : bSet 𝔹} {Γ : 𝔹}
    (H₁ : Γ ≤ injects_into x y) (H₂ : Γ ≤ injects_into y z) :
    Γ ≤ injects_into x z :=
  -- Extract witnesses f and g from the two iSup conditions, then compose
  calc Γ ≤ (⨆ f, is_func' x y f ⊓ is_inj f) ⊓ (⨆ g, is_func' y z g ⊓ is_inj g) :=
          le_inf H₁ H₂
    _ ≤ ⨆ f, (is_func' x y f ⊓ is_inj f) ⊓ (⨆ g, is_func' y z g ⊓ is_inj g) :=
          (iSup_inf_eq _ _).le
    _ ≤ ⨆ f, ⨆ g, (is_func' x y f ⊓ is_inj f) ⊓ (is_func' y z g ⊓ is_inj g) := by
          apply iSup_le; intro f
          rw [inf_iSup_eq' (a := is_func' x y f ⊓ is_inj f)
            (s := fun g => is_func' y z g ⊓ is_inj g)]
          exact iSup_le (fun g => le_iSup_of_le f (le_iSup_of_le g le_rfl))
    _ ≤ ⨆ h, is_func' x z h ⊓ is_inj h := by
          apply iSup_le; intro f; apply iSup_le; intro g
          apply le_iSup_of_le (is_func'_comp (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          exact le_inf
            (is_func'_comp_is_func' (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
            (is_func'_comp_inj (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
              (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

-- src/bvm_extras.lean:1636


-- src/bvm_extras.lean:1639


-- src/bvm_extras.lean:1653


-- src/bvm_extras.lean:1692
lemma exists_surjection_of_surjects_onto {x y : bSet 𝔹} {Γ : 𝔹}
    (H_surj : Γ ≤ surjects_onto x y) :
    Γ ≤ ⨆ f, is_function x y f ⊓ is_surj x y f :=
  -- Extract witness from surjects_onto = ⨆ f, is_func' x y f ⊓ is_surj x y f
  H_surj.trans (iSup_le fun f' =>
    le_iSup_of_le (function_of_func' inf_le_left)
      (le_inf (function_of_func'_is_function inf_le_left)
        (function_of_func'_surj_of_surj inf_le_left inf_le_right)))

-- src/bvm_extras.lean:1700


-- src/bvm_extras.lean:1703


-- src/bvm_extras.lean:1705


-- src/bvm_extras.lean:1707


-- src/bvm_extras.lean:1709
lemma mem_functions_iff {g x y : bSet 𝔹} {Γ : 𝔹} :
    (Γ ≤ g ∈ᴮ functions x y) ↔ (Γ ≤ is_function x y g) := by
  constructor
  · intro H
    -- g ∈ functions x y = ⨆ i, is_function x y ((𝒫 (prod x y)).func i) ⊓ g =ᴮ (𝒫 (prod x y)).func i
    rw [mem_unfold] at H
    apply H.trans; apply iSup_le; intro i
    simp only [functions_bval, functions_func]
    -- Each branch: is_function x y ((𝒫 prod x y).func i) ⊓ g =ᴮ (𝒫 prod x y).func i ≤ is_function x y g
    exact bv_rw' (H := inf_le_right) (ϕ := fun f => is_function x y f)
      (h_congr := B_ext_is_function_right) (H_new := inf_le_left)
  · intro H
    -- Need: Γ ≤ g ∈ᴮ functions x y
    -- Since g ⊆ prod x y (from is_function), g ∈ 𝒫 (prod x y) by bv_powerset_spec
    rw [mem_unfold]; unfold functions set_of_indicator
    -- is_function x y g = is_func x y g ⊓ is_total x y g ⊓ g ⊆ prod x y
    have Hfunc := H
    simp only [is_function] at Hfunc
    have Hsub : Γ ≤ g ⊆ᴮ prod x y := Hfunc.trans inf_le_right
    -- g ∈ 𝒫 (prod x y) means ∃ f, g =ᴮ set_of_indicator f ⊓ ...
    have Hsub2 := bv_powerset_spec.mp Hsub
    rw [mem_unfold] at Hsub2
    -- Hsub2 : Γ ≤ ⨆ i, (𝒫 prod x y).bval i ⊓ g =ᴮ (𝒫 prod x y).func i
    -- Carry both Hsub2 and H through the iSup distribution
    apply (le_inf Hsub2 H).trans
    -- (⨆ i, bval_i ⊓ g =ᴮ fi) ⊓ is_function x y g ≤ ⨆ j, is_function x y fj ⊓ g =ᴮ fj
    apply (iSup_inf_eq _ _).le.trans
    apply iSup_le; intro i; apply le_iSup_of_le i
    -- LHS: (bval_i ⊓ g =ᴮ fi) ⊓ is_function x y g
    -- Need: is_function x y fi ⊓ g =ᴮ fi
    refine le_inf ?_ (inf_le_left.trans inf_le_right)
    -- is_function x y fi via bv_rw' from g =ᴮ fi and is_function x y g
    -- H : LHS ≤ fi =ᴮ g (symmetrized), H_new : LHS ≤ is_function x y g, gives is_function x y fi
    exact bv_rw' (H := bv_symm (inf_le_left.trans inf_le_right))
      (h_congr := B_ext_is_function_right) (H_new := inf_le_right)

-- ============================================================
-- src/bvm_extras.lean:1732-1798: function_mk' section
-- ============================================================

-- src/bvm_extras.lean:1740
def functionMk' {x y : bSet 𝔹}
    (F : x.type → y.type)
    (χ : x.type → 𝔹)
    (_H_ext : ∀ i j {Γ : 𝔹}, Γ ≤ x.func i =ᴮ x.func j → Γ ≤ y.func (F i) =ᴮ y.func (F j))
    (_H_mem : ∀ i {Γ : 𝔹}, Γ ≤ x.bval i → Γ ≤ y.bval (F i) ∧ Γ ≤ χ i) : bSet 𝔹 :=
  subset.mk (fun pr : (prod x y).type => χ pr.1 ⊓ y.func pr.2 =ᴮ y.func (F pr.1))

-- src/bvm_extras.lean:1757
lemma functionMk'_is_func {x y : bSet 𝔹} {Γ : 𝔹}
    (F : x.type → y.type) (χ : x.type → 𝔹)
    (H_ext : ∀ i j {Γ' : 𝔹}, Γ' ≤ x.func i =ᴮ x.func j → Γ' ≤ y.func (F i) =ᴮ y.func (F j))
    (H_mem : ∀ i {Γ' : 𝔹}, Γ' ≤ x.bval i → Γ' ≤ y.bval (F i) ∧ Γ' ≤ χ i) :
    Γ ≤ is_func (functionMk' F χ H_ext H_mem) := by
  -- is_func g = ⨅ w₁ w₂ v₁ v₂, pair w₁ v₁ ∈ g ⊓ pair w₂ v₂ ∈ g ⟹ (w₁ =ᴮ w₂ ⟹ v₁ =ᴮ v₂)
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction, ← deduction]
  -- functionMk' = subset.mk (prod x y) (fun pr => χ pr.1 ⊓ y.func pr.2 =ᴮ y.func (F pr.1))
  -- mem_subset.mk_iff: z ∈ functionMk' ↔ ⨆ pr, z =ᴮ (prod x y).func pr ⊓ ((χ pr.1 ⊓ ...) ⊓ (prod x y).bval pr)
  set φ : (prod x y).type → 𝔹 := fun pr => χ pr.1 ⊓ y.func pr.2 =ᴮ y.func (F pr.1)
  have hfmk : functionMk' F χ H_ext H_mem = subset.mk φ := rfl
  have hmem1 : pair w₁ v₁ ∈ᴮ functionMk' F χ H_ext H_mem ≤
      ⨆ pr₁ : (prod x y).type, pair w₁ v₁ =ᴮ (prod x y).func pr₁ ⊓ (φ pr₁ ⊓ (prod x y).bval pr₁) :=
    hfmk ▸ mem_subset.mk_iff.mp le_rfl
  have hmem2 : pair w₂ v₂ ∈ᴮ functionMk' F χ H_ext H_mem ≤
      ⨆ pr₂ : (prod x y).type, pair w₂ v₂ =ᴮ (prod x y).func pr₂ ⊓ (φ pr₂ ⊓ (prod x y).bval pr₂) :=
    hfmk ▸ mem_subset.mk_iff.mp le_rfl
  -- Double iSup carry-context
  set ctx6 := Γ ⊓ (pair w₁ v₁ ∈ᴮ functionMk' F χ H_ext H_mem ⊓ pair w₂ v₂ ∈ᴮ functionMk' F χ H_ext H_mem) ⊓ w₁ =ᴮ w₂
  calc ctx6
      ≤ (⨆ pr₁, pair w₁ v₁ =ᴮ (prod x y).func pr₁ ⊓ (φ pr₁ ⊓ (prod x y).bval pr₁)) ⊓ ctx6 :=
        le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans hmem1))) le_rfl
    _ ≤ ⨆ pr₁, (pair w₁ v₁ =ᴮ (prod x y).func pr₁ ⊓ (φ pr₁ ⊓ (prod x y).bval pr₁)) ⊓ ctx6 :=
        (iSup_inf_eq _ _).le
    _ ≤ v₁ =ᴮ v₂ := by
        apply iSup_le; intro pr₁
        obtain ⟨i, j⟩ := pr₁
        simp only [prod_func, prod_bval, φ]
        -- Carry context through second iSup
        have hmem2_w2 : (pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx6 ≤
            ⨆ pr₂ : (prod x y).type, pair w₂ v₂ =ᴮ (prod x y).func pr₂ ⊓ (φ pr₂ ⊓ (prod x y).bval pr₂) :=
          le_trans inf_le_right (le_trans inf_le_left (le_trans inf_le_right (le_trans inf_le_right hmem2)))
        calc (pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx6
            ≤ (⨆ pr₂, pair w₂ v₂ =ᴮ (prod x y).func pr₂ ⊓ (φ pr₂ ⊓ (prod x y).bval pr₂)) ⊓
                ((pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx6) :=
              le_inf hmem2_w2 le_rfl
          _ ≤ ⨆ pr₂, (pair w₂ v₂ =ᴮ (prod x y).func pr₂ ⊓ (φ pr₂ ⊓ (prod x y).bval pr₂)) ⊓
                ((pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx6) :=
              (iSup_inf_eq _ _).le
          _ ≤ v₁ =ᴮ v₂ := by
              apply iSup_le; intro pr₂
              obtain ⟨i', j'⟩ := pr₂
              simp only [prod_func, prod_bval, φ]
              set ctx7 := (pair w₂ v₂ =ᴮ pair (x.func i') (y.func j') ⊓ ((χ i' ⊓ y.func j' =ᴮ y.func (F i')) ⊓ (x.bval i' ⊓ y.bval j'))) ⊓
                    ((pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx6)
              -- w₁ =ᴮ x.func i, v₁ =ᴮ y.func j
              have hw1xi : ctx7 ≤ w₁ =ᴮ x.func i :=
                inf_le_right.trans (inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_left))
              have hv1yj : ctx7 ≤ v₁ =ᴮ y.func j :=
                inf_le_right.trans (inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_right))
              -- y.func j =ᴮ y.func (F i) from the χ condition
              have hyj_yFi : ctx7 ≤ y.func j =ᴮ y.func (F i) :=
                inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
              -- w₂ =ᴮ x.func i', v₂ =ᴮ y.func j'
              have hw2xi' : ctx7 ≤ w₂ =ᴮ x.func i' :=
                inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_left)
              have hv2yj' : ctx7 ≤ v₂ =ᴮ y.func j' :=
                inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_right)
              -- y.func j' =ᴮ y.func (F i') from the χ condition
              have hyj'_yFi' : ctx7 ≤ y.func j' =ᴮ y.func (F i') :=
                inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
              -- w₁ =ᴮ w₂ (from ctx6)
              have hw12 : ctx7 ≤ w₁ =ᴮ w₂ :=
                inf_le_right.trans (inf_le_right.trans inf_le_right)
              -- x.func i =ᴮ x.func i'
              have hxi_xi' : ctx7 ≤ x.func i =ᴮ x.func i' :=
                bv_trans (bv_symm hw1xi) (bv_trans hw12 hw2xi')
              -- y.func (F i) =ᴮ y.func (F i') from H_ext
              have hyFi_yFi' : ctx7 ≤ y.func (F i) =ᴮ y.func (F i') :=
                H_ext i i' hxi_xi'
              -- v₁ =ᴮ y.func j =ᴮ y.func (F i) =ᴮ y.func (F i') =ᴮ y.func j' =ᴮ v₂ (symm)
              exact bv_trans hv1yj (bv_trans hyj_yFi (bv_trans hyFi_yFi' (bv_trans (bv_symm hyj'_yFi') (bv_symm hv2yj'))))

-- src/bvm_extras.lean:1767
lemma functionMk'_is_total {x y : bSet 𝔹} {Γ : 𝔹}
    (F : x.type → y.type) (χ : x.type → 𝔹)
    (H_ext : ∀ i j {Γ' : 𝔹}, Γ' ≤ x.func i =ᴮ x.func j → Γ' ≤ y.func (F i) =ᴮ y.func (F j))
    (H_mem : ∀ i {Γ' : 𝔹}, Γ' ≤ x.bval i → Γ' ≤ y.bval (F i) ∧ Γ' ≤ χ i) :
    Γ ≤ is_total x y (functionMk' F χ H_ext H_mem) := by
  -- Work in the is_total' form since it uses x.bval/x.func indices
  rw [is_total_iff_is_total']
  unfold is_total'
  apply le_iInf; intro i; rw [← deduction]
  -- Goal: Γ ⊓ x.bval i ≤ ⨆ j, y.bval j ⊓ pair (x.func i) (y.func j) ∈ᴮ (functionMk' ...)
  obtain ⟨hyF, hχ⟩ := H_mem i inf_le_right
  apply le_iSup_of_le (F i)
  -- Goal: Γ ⊓ x.bval i ≤ y.bval (F i) ⊓ pair (x.func i) (y.func (F i)) ∈ᴮ (functionMk' ...)
  refine le_inf hyF ?_
  rw [mem_unfold]
  apply le_iSup_of_le (i, F i)
  -- Goal: Γ ⊓ x.bval i ≤ (χ i ⊓ y.func (F i) =ᴮ y.func (F i)) ⊓
  --   pair (x.func i) (y.func (F i)) =ᴮ pair (x.func (i, F i).1) (y.func (i, F i).2)
  -- (functionMk' ...).bval (i, F i) = (χ i ⊓ y.func (F i) =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval (F i))
  -- (functionMk' ...).func (i, F i) = pair (x.func i) (y.func (F i))
  simp only [functionMk', subset.mk, set_of_indicator_bval, set_of_indicator_func, prod_func, prod_bval]
  refine le_inf (le_inf (le_inf hχ bv_refl) (le_inf inf_le_right hyF)) bv_refl

-- src/bvm_extras.lean:1774
lemma functionMk'_is_subset {x y : bSet 𝔹} {Γ : 𝔹}
    (F : x.type → y.type) (χ : x.type → 𝔹)
    (H_ext : ∀ i j {Γ' : 𝔹}, Γ' ≤ x.func i =ᴮ x.func j → Γ' ≤ y.func (F i) =ᴮ y.func (F j))
    (H_mem : ∀ i {Γ' : 𝔹}, Γ' ≤ x.bval i → Γ' ≤ y.bval (F i) ∧ Γ' ≤ χ i) :
    Γ ≤ functionMk' F χ H_ext H_mem ⊆ᴮ prod x y :=
  subset.mk_subset

-- src/bvm_extras.lean:1780
lemma functionMk'_is_function {x y : bSet 𝔹} {Γ : 𝔹}
    (F : x.type → y.type) (χ : x.type → 𝔹)
    (H_ext : ∀ i j {Γ' : 𝔹}, Γ' ≤ x.func i =ᴮ x.func j → Γ' ≤ y.func (F i) =ᴮ y.func (F j))
    (H_mem : ∀ i {Γ' : 𝔹}, Γ' ≤ x.bval i → Γ' ≤ y.bval (F i) ∧ Γ' ≤ χ i) :
    Γ ≤ is_function x y (functionMk' F χ H_ext H_mem) :=
  le_inf (le_inf (functionMk'_is_func F χ H_ext H_mem) (functionMk'_is_total F χ H_ext H_mem))
         (functionMk'_is_subset F χ H_ext H_mem)

-- src/bvm_extras.lean:1788
lemma functionMk'_is_inj {x y : bSet 𝔹} {Γ : 𝔹}
    (F : x.type → y.type) (χ : x.type → 𝔹)
    (H_ext : ∀ i j {Γ' : 𝔹}, Γ' ≤ x.func i =ᴮ x.func j → Γ' ≤ y.func (F i) =ᴮ y.func (F j))
    (H_mem : ∀ i {Γ' : 𝔹}, Γ' ≤ x.bval i → Γ' ≤ y.bval (F i) ∧ Γ' ≤ χ i)
    (H_inj : ∀ i j {Γ'' : 𝔹}, Γ'' ≤ y.func (F i) =ᴮ y.func (F j) → Γ'' ≤ x.func i =ᴮ x.func j) :
    Γ ≤ is_inj (functionMk' F χ H_ext H_mem) := by
  -- is_inj g = ⨅ w₁ w₂ v₁ v₂, pair w₁ v₁ ∈ g ⊓ pair w₂ v₂ ∈ g ⊓ v₁ =ᴮ v₂ ⟹ w₁ =ᴮ w₂
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction]
  -- functionMk' = subset.mk φ where φ pr = χ pr.1 ⊓ y.func pr.2 =ᴮ y.func (F pr.1)
  set φ : (prod x y).type → 𝔹 := fun pr => χ pr.1 ⊓ y.func pr.2 =ᴮ y.func (F pr.1)
  have hfmk : functionMk' F χ H_ext H_mem = subset.mk φ := rfl
  -- mem_subset.mk_iff: pair w₁ v₁ ∈ functionMk' ↔ ⨆ pr, pair w₁ v₁ =ᴮ (prod x y).func pr ⊓ (φ pr ⊓ (prod x y).bval pr)
  have hmem1 : pair w₁ v₁ ∈ᴮ functionMk' F χ H_ext H_mem ≤
      ⨆ pr₁ : (prod x y).type, pair w₁ v₁ =ᴮ (prod x y).func pr₁ ⊓ (φ pr₁ ⊓ (prod x y).bval pr₁) :=
    hfmk ▸ mem_subset.mk_iff.mp le_rfl
  have hmem2 : pair w₂ v₂ ∈ᴮ functionMk' F χ H_ext H_mem ≤
      ⨆ pr₂ : (prod x y).type, pair w₂ v₂ =ᴮ (prod x y).func pr₂ ⊓ (φ pr₂ ⊓ (prod x y).bval pr₂) :=
    hfmk ▸ mem_subset.mk_iff.mp le_rfl
  -- The goal context is: Γ ⊓ (pair w₁ v₁ ∈ fm' ⊓ pair w₂ v₂ ∈ fm' ⊓ v₁ =ᴮ v₂) ≤ w₁ =ᴮ w₂
  -- Double iSup carry-context
  set ctx := Γ ⊓ (pair w₁ v₁ ∈ᴮ functionMk' F χ H_ext H_mem ⊓ pair w₂ v₂ ∈ᴮ functionMk' F χ H_ext H_mem ⊓ v₁ =ᴮ v₂)
  calc ctx
      ≤ (⨆ pr₁, pair w₁ v₁ =ᴮ (prod x y).func pr₁ ⊓ (φ pr₁ ⊓ (prod x y).bval pr₁)) ⊓ ctx :=
        le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans hmem1))) le_rfl
    _ ≤ ⨆ pr₁, (pair w₁ v₁ =ᴮ (prod x y).func pr₁ ⊓ (φ pr₁ ⊓ (prod x y).bval pr₁)) ⊓ ctx :=
        (iSup_inf_eq _ _).le
    _ ≤ w₁ =ᴮ w₂ := by
        apply iSup_le; intro pr₁; obtain ⟨i, j⟩ := pr₁
        simp only [prod_func, prod_bval, φ]
        have hmem2_w2 : (pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx ≤
            ⨆ pr₂ : (prod x y).type, pair w₂ v₂ =ᴮ (prod x y).func pr₂ ⊓ (φ pr₂ ⊓ (prod x y).bval pr₂) :=
          inf_le_right.trans (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans hmem2)))
        calc (pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx
            ≤ (⨆ pr₂, pair w₂ v₂ =ᴮ (prod x y).func pr₂ ⊓ (φ pr₂ ⊓ (prod x y).bval pr₂)) ⊓
                ((pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx) :=
              le_inf hmem2_w2 le_rfl
          _ ≤ ⨆ pr₂, (pair w₂ v₂ =ᴮ (prod x y).func pr₂ ⊓ (φ pr₂ ⊓ (prod x y).bval pr₂)) ⊓
                ((pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx) :=
              (iSup_inf_eq _ _).le
          _ ≤ w₁ =ᴮ w₂ := by
              apply iSup_le; intro pr₂; obtain ⟨i', j'⟩ := pr₂
              simp only [prod_func, prod_bval, φ]
              set ctx8 := (pair w₂ v₂ =ᴮ pair (x.func i') (y.func j') ⊓ ((χ i' ⊓ y.func j' =ᴮ y.func (F i')) ⊓ (x.bval i' ⊓ y.bval j'))) ⊓
                    ((pair w₁ v₁ =ᴮ pair (x.func i) (y.func j) ⊓ ((χ i ⊓ y.func j =ᴮ y.func (F i)) ⊓ (x.bval i ⊓ y.bval j))) ⊓ ctx)
              -- w₁ =ᴮ x.func i, v₁ =ᴮ y.func j
              have hw1xi : ctx8 ≤ w₁ =ᴮ x.func i :=
                inf_le_right.trans (inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_left))
              have hv1yj : ctx8 ≤ v₁ =ᴮ y.func j :=
                inf_le_right.trans (inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_right))
              -- y.func j =ᴮ y.func (F i)
              have hyj_yFi : ctx8 ≤ y.func j =ᴮ y.func (F i) :=
                inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
              -- w₂ =ᴮ x.func i', v₂ =ᴮ y.func j'
              have hw2xi' : ctx8 ≤ w₂ =ᴮ x.func i' :=
                inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_left)
              have hv2yj' : ctx8 ≤ v₂ =ᴮ y.func j' :=
                inf_le_left.trans (inf_le_left.trans eq_of_eq_pair_right)
              -- y.func j' =ᴮ y.func (F i')
              have hyj'_yFi' : ctx8 ≤ y.func j' =ᴮ y.func (F i') :=
                inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
              -- v₁ =ᴮ v₂
              have hv12 : ctx8 ≤ v₁ =ᴮ v₂ :=
                inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
              -- v₁ =ᴮ y.func j =ᴮ y.func (F i) and v₂ =ᴮ y.func j' =ᴮ y.func (F i')
              -- v₁ =ᴮ v₂ → y.func (F i) =ᴮ y.func (F i') (via chain)
              have hyFi_yFi' : ctx8 ≤ y.func (F i) =ᴮ y.func (F i') :=
                bv_trans (bv_symm (bv_trans hv1yj hyj_yFi)) (bv_trans hv12 (bv_trans hv2yj' hyj'_yFi'))
              -- H_inj: y.func (F i) =ᴮ y.func (F i') → x.func i =ᴮ x.func i'
              have hxi_xi' : ctx8 ≤ x.func i =ᴮ x.func i' := H_inj i i' hyFi_yFi'
              -- w₁ =ᴮ w₂ via w₁ =ᴮ x.func i =ᴮ x.func i' =ᴮ w₂ (symm)
              exact bv_trans hw1xi (bv_trans hxi_xi' (bv_symm hw2xi'))

-- ============================================================
-- src/bvm_extras.lean:1800-1888: inj_inverse section
-- ============================================================

-- src/bvm_extras.lean:1806
def inj_inverse {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f) : bSet 𝔹 :=
  subset.mk (fun pr : (prod (image x y f) x).type =>
    pair (x.func pr.2) ((image x y f).func pr.1) ∈ᴮ f)

-- src/bvm_extras.lean:1809
lemma mem_inj_inverse_iff {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f)
    {Γ' : 𝔹} {b a : bSet 𝔹} :
    Γ' ≤ pair b a ∈ᴮ inj_inverse H_func H_inj ↔
      Γ' ≤ a ∈ᴮ x ∧ Γ' ≤ b ∈ᴮ y ∧ Γ' ≤ pair a b ∈ᴮ f := by
  simp only [inj_inverse]
  constructor
  · intro H
    -- Forward: pair b a ∈ inj_inverse → a ∈ x ∧ b ∈ y ∧ pair a b ∈ f
    have H_iSup := mem_subset.mk_iff.mp H
    -- H_iSup : Γ' ≤ ⨆ pr, pair b a =ᴮ (prod (image x y f) x).func pr ⊓ (χ pr ⊓ bval pr)
    -- Use exists_convert to extract a concrete (i, j) with all conditions
    -- The B_ext for the whole conjunction:
    -- fun pr => pair b a =ᴮ pair ((image x y f).func pr.1) (x.func pr.2) ⊓ ...
    -- We need to extract a single (i,j) and derive a ∈ x, b ∈ y, pair a b ∈ f
    -- Use carries: H_iSup gives us that for any consistent proof we can check all three
    -- Strategy: prove each component using classical extraction separately from H_iSup
    -- For a ∈ x: carry-context from H_iSup via (i,j) → a =ᴮ x.func j → a ∈ x
    refine ⟨?_, ?_, ?_⟩
    · -- a ∈ x
      -- ctx for (i,j): pair_eq ⊓ (f_cond ⊓ (img_bval ⊓ x_bval))
      apply H_iSup.trans; apply iSup_le; intro ⟨i, j⟩
      simp only [prod_func, prod_bval]
      -- Extract equalities from the pair equality at top
      -- LHS = A ⊓ B where A = pair b a =ᴮ pair ((image x y f).func i) (x.func j)
      --                     B = pair (x.func j) ((image x y f).func i) ∈ f ⊓ (img_bval ⊓ x_bval)
      -- a =ᴮ x.func j from pair_eq_pair_iff.mp inf_le_left
      -- x.bval j from inf_le_right ∘ inf_le_right ∘ inf_le_right
      exact bv_rw' (H := (pair_eq_pair_iff.mp inf_le_left).2)
        (ϕ := fun z => z ∈ᴮ x) (h_congr := B_ext_mem_left)
        (H_new := (inf_le_right.trans (inf_le_right.trans inf_le_right)).trans (mem_mk' x j))
    · -- b ∈ y
      apply H_iSup.trans; apply iSup_le; intro ⟨i, j⟩
      simp only [prod_func, prod_bval]
      exact mem_of_mem_subset image_subset
        (bv_rw' (H := (pair_eq_pair_iff.mp inf_le_left).1)
          (ϕ := fun z => z ∈ᴮ image x y f) (h_congr := B_ext_mem_left)
          (H_new := (inf_le_right.trans (inf_le_right.trans inf_le_left)).trans
            (mem_mk' (image x y f) i)))
    · -- pair a b ∈ f
      apply H_iSup.trans; apply iSup_le; intro ⟨i, j⟩
      simp only [prod_func, prod_bval]
      exact bv_rw' (H := (pair_eq_pair_iff.mp inf_le_left).2)
        (ϕ := fun z => pair z b ∈ᴮ f) (h_congr := B_ext_pair_mem_left)
        (H_new := bv_rw' (H := (pair_eq_pair_iff.mp inf_le_left).1)
          (ϕ := fun z => pair (x.func j) z ∈ᴮ f) (h_congr := B_ext_pair_mem_right)
          (H_new := inf_le_right.trans inf_le_left))
  · intro ⟨Ha, Hb, Hf⟩
    -- Backward: a ∈ x ∧ b ∈ y ∧ pair a b ∈ f → pair b a ∈ inj_inverse
    rw [mem_subset.mk_iff]
    simp only [prod_func, prod_bval]
    -- Extract i from b ∈ image x y f: b ∈ y ⊆ image x y f? No, image ⊆ y.
    -- Actually b ∈ y, and we need b ∈ image x y f via mem_image_iff
    -- Actually: b is an element with pair a b ∈ f and a ∈ x, so b ∈ image x y f
    have Hb_img : Γ' ≤ b ∈ᴮ image x y f := by
      apply (mem_image_iff).mpr
      exact ⟨Hb, le_iSup_of_le a (le_inf Ha Hf)⟩
    -- Extract i from Hb_img
    have Hb_iSup : Γ' ≤ ⨆ i : (image x y f).type, (image x y f).bval i ⊓ b =ᴮ (image x y f).func i := by
      rw [← mem_unfold]; exact Hb_img
    -- Extract j from a ∈ x
    have Ha_iSup : Γ' ≤ ⨆ j : x.type, x.bval j ⊓ a =ᴮ x.func j := by
      rw [← mem_unfold]; exact Ha
    -- Extract i, j via carry-context
    apply le_trans (le_inf Hb_iSup le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro i
    apply le_trans (le_inf (inf_le_right.trans Ha_iSup) le_rfl)
    rw [iSup_inf_eq']; apply iSup_le; intro j
    -- ctx_j = (x.bval j ⊓ a =ᴮ x.func j) ⊓ ((image x y f).bval i ⊓ b =ᴮ (image x y f).func i) ⊓ Γ'
    apply le_iSup_of_le (i, j)
    simp only [prod_func, prod_bval]
    -- Need: pair b a =ᴮ pair ((image x y f).func i) (x.func j) ⊓
    --       (pair (x.func j) ((image x y f).func i) ∈ f ⊓
    --        ((image x y f).bval i ⊓ x.bval j))
    -- lhs = (x.bval j ⊓ a =ᴮ x.func j) ⊓ ((image x y f).bval i ⊓ b =ᴮ (image x y f).func i) ⊓ Γ'
    refine le_inf (pair_congr
        (show _ ≤ b =ᴮ (image x y f).func i from
          inf_le_right.trans (inf_le_left.trans inf_le_right))
        (show _ ≤ a =ᴮ x.func j from
          inf_le_left.trans inf_le_right))
      (le_inf ?_ ?_)
    · -- pair (x.func j) ((image x y f).func i) ∈ f
      -- from pair a b ∈ f via bv_rw' with a =ᴮ x.func j and b =ᴮ (image x y f).func i
      exact bv_rw'
        (H := bv_symm (show _ ≤ a =ᴮ x.func j from inf_le_left.trans inf_le_right))
        (ϕ := fun z => pair z ((image x y f).func i) ∈ᴮ f)
        (h_congr := B_ext_pair_mem_left)
        (H_new := bv_rw'
          (H := bv_symm (show _ ≤ b =ᴮ (image x y f).func i from
            inf_le_right.trans (inf_le_left.trans inf_le_right)))
          (ϕ := fun z => pair a z ∈ᴮ f)
          (h_congr := B_ext_pair_mem_right)
          (H_new := inf_le_right.trans (inf_le_right.trans Hf)))
    · -- (image x y f).bval i ⊓ x.bval j
      exact le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
                   (inf_le_left.trans inf_le_left)

-- src/bvm_extras.lean:1841
lemma inj_inverse_is_func {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f) :
    Γ ≤ is_func (inj_inverse H_func H_inj) := by
  -- Given pair v₁ w₁ ∈ inv, pair v₂ w₂ ∈ inv, v₁ = v₂ → w₁ = w₂
  -- From mem_inj_inverse_iff: w₁ ∈ x, v₁ ∈ y, pair w₁ v₁ ∈ f
  -- and: w₂ ∈ x, v₂ ∈ y, pair w₂ v₂ ∈ f
  -- Since v₁ = v₂ and pair w₁ v₁ ∈ f and pair w₂ v₂ ∈ f, by is_inj f: w₁ = w₂
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction, ← deduction]
  -- ctx = (Γ ⊓ (pair w₁ v₁ ∈ inv ⊓ pair w₂ v₂ ∈ inv)) ⊓ w₁ =ᴮ w₂
  have H_mem₁ := (mem_inj_inverse_iff H_func H_inj).mp
    (show (Γ ⊓ (pair w₁ v₁ ∈ᴮ inj_inverse H_func H_inj ⊓
                pair w₂ v₂ ∈ᴮ inj_inverse H_func H_inj)) ⊓ w₁ =ᴮ w₂ ≤
         pair w₁ v₁ ∈ᴮ inj_inverse H_func H_inj from
      inf_le_left.trans (inf_le_right.trans inf_le_left))
  have H_mem₂ := (mem_inj_inverse_iff H_func H_inj).mp
    (show (Γ ⊓ (pair w₁ v₁ ∈ᴮ inj_inverse H_func H_inj ⊓
                pair w₂ v₂ ∈ᴮ inj_inverse H_func H_inj)) ⊓ w₁ =ᴮ w₂ ≤
         pair w₂ v₂ ∈ᴮ inj_inverse H_func H_inj from
      inf_le_left.trans (inf_le_right.trans inf_le_right))
  -- H_mem₁.2.2 : ctx ≤ pair v₁ w₁ ∈ f, H_mem₂.2.2 : ctx ≤ pair v₂ w₂ ∈ f
  -- w₁ =ᴮ w₂: inf_le_right
  -- pair v₁ w₁ ∈ f and pair v₂ w₂ ∈ f, w₁ = w₂ → v₁ = v₂ by is_inj
  exact eq_of_is_inj_of_eq (inf_le_left.trans (inf_le_left.trans H_inj))
    inf_le_right H_mem₁.2.2 H_mem₂.2.2

-- src/bvm_extras.lean:1850
lemma inj_inverse_is_total {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f) :
    Γ ≤ is_total (image x y f) x (inj_inverse H_func H_inj) := by
  unfold is_total
  apply le_iInf; intro z; rw [← deduction]
  -- ctx₀ = Γ ⊓ z ∈ image x y f
  -- From mem_image_iff: z ∈ y and ⨆ z', z' ∈ x ⊓ pair z' z ∈ f
  have Hz_mem := (mem_image_iff.mp (show Γ ⊓ z ∈ᴮ image x y f ≤ z ∈ᴮ image x y f from
    inf_le_right))
  have Hz_y := Hz_mem.1
  have Hz_iSup := Hz_mem.2
  obtain ⟨z', Hz'⟩ := exists_convert Hz_iSup (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)
  -- Hz' : ctx₀ ≤ z' ∈ x ⊓ pair z' z ∈ f
  apply le_iSup_of_le z'
  refine le_inf (Hz'.trans inf_le_left) ?_
  -- pair z z' ∈ inj_inverse via mem_inj_inverse_iff.mpr
  apply (mem_inj_inverse_iff H_func H_inj).mpr
  exact ⟨Hz'.trans inf_le_left, Hz_y, Hz'.trans inf_le_right⟩

-- src/bvm_extras.lean:1858
lemma inj_inverse_is_func' {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f) :
    Γ ≤ is_func' (image x y f) x (inj_inverse H_func H_inj) :=
  le_inf (inj_inverse_is_func H_func H_inj) (inj_inverse_is_total H_func H_inj)

-- src/bvm_extras.lean:1865
lemma inj_inverse_is_surj {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f) :
    Γ ≤ is_surj (image x y f) x (inj_inverse H_func H_inj) := by
  unfold is_surj
  apply le_iInf; intro z; rw [← deduction]
  -- ctx₀ = Γ ⊓ z ∈ x
  -- Get w₂ ∈ y ⊓ pair z w₂ ∈ f from is_total H_func at z
  have H_tot := is_total_of_is_func' H_func
  have H_tot_z : Γ ⊓ z ∈ᴮ x ≤ ⨆ w₂, w₂ ∈ᴮ y ⊓ pair z w₂ ∈ᴮ f :=
    le_trans (le_inf (inf_le_left.trans (H_tot.trans (iInf_le _ z))) inf_le_right) bv_imp_elim
  obtain ⟨w₂, Hw₂⟩ := exists_convert H_tot_z (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  -- Hw₂ : ctx₀ ≤ w₂ ∈ y ⊓ pair z w₂ ∈ f
  apply le_iSup_of_le w₂
  refine le_inf ?_ ?_
  · -- w₂ ∈ image x y f: use mem_image_iff.mpr
    apply mem_image_iff.mpr
    exact ⟨Hw₂.trans inf_le_left, le_iSup_of_le z (le_inf inf_le_right (Hw₂.trans inf_le_right))⟩
  · -- pair w₂ z ∈ inj_inverse
    apply (mem_inj_inverse_iff H_func H_inj).mpr
    exact ⟨inf_le_right, Hw₂.trans inf_le_left, Hw₂.trans inf_le_right⟩

-- src/bvm_extras.lean:1875
lemma inj_inverse_subset_prod {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f) :
    Γ ≤ inj_inverse H_func H_inj ⊆ᴮ prod (image x y f) x :=
  subset.mk_subset

-- src/bvm_extras.lean:1877
lemma inj_inverse_is_function {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f) :
    Γ ≤ is_function (image x y f) x (inj_inverse H_func H_inj) :=
  le_inf (inj_inverse_is_func' H_func H_inj) (inj_inverse_subset_prod H_func H_inj)

-- src/bvm_extras.lean:1880
lemma inj_inverse_is_inj {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_func' x y f) (H_inj : Γ ≤ is_inj f) :
    Γ ≤ is_inj (inj_inverse H_func H_inj) := by
  -- is_inj inv = ⨅ w₁ w₂ v₁ v₂, pair w₁ v₁ ∈ inv ⊓ pair w₂ v₂ ∈ inv ⊓ v₁ = v₂ ⟹ w₁ = w₂
  -- pair w₁ v₁ ∈ inv → v₁ ∈ x, w₁ ∈ y, pair v₁ w₁ ∈ f
  -- pair w₂ v₂ ∈ inv → v₂ ∈ x, w₂ ∈ y, pair v₂ w₂ ∈ f
  -- v₁ = v₂, pair v₁ w₁ ∈ f, pair v₂ w₂ ∈ f → w₁ = w₂ via is_func' f
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction]
  -- ctx = Γ ⊓ (pair w₁ v₁ ∈ inv ⊓ pair w₂ v₂ ∈ inv ⊓ v₁ =ᴮ v₂)
  have H_mem₁ := (mem_inj_inverse_iff H_func H_inj).mp
    (show Γ ⊓ (pair w₁ v₁ ∈ᴮ inj_inverse H_func H_inj ⊓
               pair w₂ v₂ ∈ᴮ inj_inverse H_func H_inj ⊓ v₁ =ᴮ v₂) ≤
         pair w₁ v₁ ∈ᴮ inj_inverse H_func H_inj from
      inf_le_right.trans (inf_le_left.trans inf_le_left))
  have H_mem₂ := (mem_inj_inverse_iff H_func H_inj).mp
    (show Γ ⊓ (pair w₁ v₁ ∈ᴮ inj_inverse H_func H_inj ⊓
               pair w₂ v₂ ∈ᴮ inj_inverse H_func H_inj ⊓ v₁ =ᴮ v₂) ≤
         pair w₂ v₂ ∈ᴮ inj_inverse H_func H_inj from
      inf_le_right.trans (inf_le_left.trans inf_le_right))
  -- H_mem₁.2.2 : ctx ≤ pair v₁ w₁ ∈ f, H_mem₂.2.2 : ctx ≤ pair v₂ w₂ ∈ f
  -- v₁ =ᴮ v₂: inf_le_right.trans inf_le_right
  -- w₁ = w₂ via is_func' f
  exact eq_of_is_func'_of_eq (inf_le_left.trans H_func)
    (inf_le_right.trans inf_le_right) H_mem₁.2.2 H_mem₂.2.2

-- ============================================================
-- src/bvm_extras.lean:1890-1900: injective_function_inverse section
-- ============================================================

section injective_function_inverse_section
variable {Γ : 𝔹}

-- src/bvm_extras.lean:1892
def injective_function_inverse {x y f : bSet 𝔹} (H_inj : Γ ≤ is_injective_function x y f) :
    bSet 𝔹 :=
  inj_inverse (is_func'_of_is_injective_function H_inj)
              (is_inj_of_is_injective_function H_inj)

-- src/bvm_extras.lean:1895
lemma injective_function_inverse_is_injective_function {x y f : bSet 𝔹}
    {H_inj : Γ ≤ is_injective_function x y f} :
    Γ ≤ is_injective_function (image x y f) x (injective_function_inverse H_inj) :=
  le_inf (inj_inverse_is_function _ _) (inj_inverse_is_inj _ _)

-- src/bvm_extras.lean:1898


end injective_function_inverse_section

-- ============================================================
-- src/bvm_extras.lean:1902-1927: function_eval section
-- ============================================================

-- Helper: get existential from is_total
private lemma function_eval_exists {x y f : bSet 𝔹} {Γ : 𝔹}
    (H_func : Γ ≤ is_function x y f) (z : bSet 𝔹) (H_mem : Γ ≤ z ∈ᴮ x) :
    ∃ w, Γ ≤ w ∈ᴮ y ⊓ pair z w ∈ᴮ f :=
  -- From is_total, specialize at z, apply bv_imp_elim, then exists_convert
  have H_total_spec : Γ ≤ z ∈ᴮ x ⟹ ⨆ w₂, w₂ ∈ᴮ y ⊓ pair z w₂ ∈ᴮ f :=
    le_trans (is_total_of_is_function H_func) (iInf_le _ z)
  have H_ex : Γ ≤ ⨆ w₂, w₂ ∈ᴮ y ⊓ pair z w₂ ∈ᴮ f :=
    le_trans (le_inf H_total_spec H_mem) bv_imp_elim
  exists_convert H_ex (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)

-- src/bvm_extras.lean:1906
noncomputable def function_eval {x y f : bSet 𝔹} {Γ : 𝔹} (H_func : Γ ≤ is_function x y f)
    (z : bSet 𝔹) (H_mem : Γ ≤ z ∈ᴮ x) : bSet 𝔹 :=
  (function_eval_exists H_func z H_mem).choose

-- src/bvm_extras.lean:1914
lemma function_eval_spec {x y f : bSet 𝔹} {Γ : 𝔹} {H_func : Γ ≤ is_function x y f}
    {z : bSet 𝔹} {H_mem : Γ ≤ z ∈ᴮ x} :
    Γ ≤ (function_eval H_func z H_mem) ∈ᴮ y ⊓ pair z (function_eval H_func z H_mem) ∈ᴮ f :=
  (function_eval_exists H_func z H_mem).choose_spec

-- src/bvm_extras.lean:1921
lemma function_eval_mem_codomain {x y f : bSet 𝔹} {Γ : 𝔹} {H_func : Γ ≤ is_function x y f}
    {z : bSet 𝔹} {H_mem : Γ ≤ z ∈ᴮ x} :
    Γ ≤ (function_eval H_func z H_mem) ∈ᴮ y :=
  function_eval_spec.trans inf_le_left

-- src/bvm_extras.lean:1924
lemma function_eval_pair_mem {x y f : bSet 𝔹} {Γ : 𝔹} {H_func : Γ ≤ is_function x y f}
    {z : bSet 𝔹} {H_mem : Γ ≤ z ∈ᴮ x} :
    Γ ≤ pair z (function_eval H_func z H_mem) ∈ᴮ f :=
  function_eval_spec.trans inf_le_right

-- ============================================================
-- src/bvm_extras.lean:1930: surjects_onto_of_injects_into
-- ============================================================

-- src/bvm_extras.lean:1930
lemma surjects_onto_of_injects_into' {x y : bSet 𝔹} {Γ} (H_inj : Γ ≤ injects_into x y)
    (H_exists_mem : Γ ≤ exists_mem x) : Γ ≤ surjects_onto y x := by
  -- surjects_onto y x = ⨆ g, is_func' y x g ⊓ is_surj y x g
  -- larger_than y x = ⨆ S, ⨆ h, S ⊆ y ⊓ is_func' S x h ⊓ is_surj S x h
  -- Witness: S = image x y f, h = inj_inverse H_func H_inj
  -- from H_inj: f with is_func' x y f and is_inj f
  apply surjects_onto_of_larger_than_and_exists_mem _ H_exists_mem
  -- Goal: Γ ≤ larger_than y x
  simp only [larger_than, injects_into] at *
  -- H_inj : Γ ≤ ⨆ f, is_func' x y f ⊓ is_inj f
  apply le_trans (le_inf H_inj le_rfl)
  rw [iSup_inf_eq']; apply iSup_le; intro f
  -- ctx_f = (is_func' x y f ⊓ is_inj f) ⊓ Γ
  -- provide S = image x y f, h = inj_inverse
  apply le_iSup_of_le (image x y f)
  apply le_iSup_of_le (inj_inverse
    (inf_le_left.trans inf_le_left : _ ≤ is_func' x y f)
    (inf_le_left.trans inf_le_right : _ ≤ is_inj f))
  -- Need: S ⊆ y ⊓ is_func' S x h ⊓ is_surj S x h
  refine le_inf (le_inf image_subset (le_inf ?_ ?_)) ?_
  · -- is_func (inj_inverse ...): is_func part of is_func'
    exact inj_inverse_is_func (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
  · -- is_total: is_total part of is_func'
    exact inj_inverse_is_total (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
  · -- is_surj
    exact inj_inverse_is_surj (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)

-- ============================================================
-- src/bvm_extras.lean:1956-1989: functionMk (= function.mk) and check''
-- ============================================================

-- src/bvm_extras.lean:1956: function.mk renamed to functionMk
-- (functionMk' already exists; this is a different construction called function.mk in Lean 3)

-- src/bvm_extras.lean:1972: check' named check'' to avoid collision

-- src/bvm_extras.lean:1978
lemma functionMk_is_func {u : bSet 𝔹} (F : u.type → bSet 𝔹)
    (h_congr : ∀ i j, u.func i =ᴮ u.func j ≤ F i =ᴮ F j) :
    (⊤ : 𝔹) ≤ is_func (functionMk F h_congr) := by
  -- is_func g = ⨅ w₁ w₂ v₁ v₂, pair w₁ v₁ ∈ g ⊓ pair w₂ v₂ ∈ g ⊓ w₁ =ᴮ w₂ ⟹ v₁ =ᴮ v₂
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction, top_inf_eq]
  -- Goal: pair w₁ v₁ ∈ functionMk ⊓ pair w₂ v₂ ∈ functionMk ≤ w₁ =ᴮ w₂ ⟹ v₁ =ᴮ v₂
  -- Extract i from pair w₁ v₁ ∈ functionMk
  have hmem_left : pair w₁ v₁ ∈ᴮ (functionMk F h_congr : bSet 𝔹) ≤
      ⨆ i : u.type, u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i) := by
    simp only [mem_unfold, functionMk_type, functionMk_bval, functionMk_func]; exact le_rfl
  have hmem_right : pair w₂ v₂ ∈ᴮ (functionMk F h_congr : bSet 𝔹) ≤
      ⨆ j : u.type, u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j) := by
    simp only [mem_unfold, functionMk_type, functionMk_bval, functionMk_func]; exact le_rfl
  -- Carry context through double iSup
  calc pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr)
      ≤ (⨆ i, u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
          (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr)) :=
        le_inf (inf_le_left.trans hmem_left) le_rfl
    _ ≤ ⨆ i, (u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
          (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr)) :=
        (iSup_inf_eq _ _).le
    _ ≤ w₁ =ᴮ w₂ ⟹ v₁ =ᴮ v₂ := by
        apply iSup_le; intro i
        calc (u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
              (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr))
            ≤ (⨆ j, u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j)) ⊓
                ((u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
                  (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr))) :=
              le_inf (inf_le_right.trans (inf_le_right.trans hmem_right)) le_rfl
          _ ≤ ⨆ j, (u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j)) ⊓
                ((u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
                  (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr))) :=
              (iSup_inf_eq _ _).le
          _ ≤ w₁ =ᴮ w₂ ⟹ v₁ =ᴮ v₂ := by
              apply iSup_le; intro j
              -- Context: (u.bval j ⊓ w₂v₂=pair(Func j)(F j)) ⊓ (u.bval i ⊓ w₁v₁=pair(Func i)(F i)) ⊓ ...
              have hw1 : (u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j)) ⊓
                    ((u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
                      (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr))) ≤
                    pair w₁ v₁ =ᴮ pair (u.func i) (F i) :=
                inf_le_right.trans (inf_le_left.trans inf_le_right)
              have hw2 : (u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j)) ⊓
                    ((u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
                      (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr))) ≤
                    pair w₂ v₂ =ᴮ pair (u.func j) (F j) :=
                inf_le_left.trans inf_le_right
              rw [← deduction]
              -- Goal: ctx ⊓ w₁ =ᴮ w₂ ≤ v₁ =ᴮ v₂
              -- w₁ =ᴮ u.func i (from hw1: pair_eq_pair_left)
              -- w₂ =ᴮ u.func j (from hw2: pair_eq_pair_left)
              -- v₁ =ᴮ F i (from hw1: pair_eq_pair_right)
              -- v₂ =ᴮ F j (from hw2: pair_eq_pair_right)
              -- F i =ᴮ F j from h_congr (since w₁ =ᴮ w₂ = u.func i =ᴮ u.func j via bv_trans)
              set ctx4 := (u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j)) ⊓
                    ((u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
                      (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr)))
              -- v₁ =ᴮ F i
              have hv1_Fi : ctx4 ⊓ w₁ =ᴮ w₂ ≤ v₁ =ᴮ F i :=
                le_trans inf_le_left (le_trans hw1 eq_of_eq_pair_right)
              -- v₂ =ᴮ F j
              have hv2_Fj : ctx4 ⊓ w₁ =ᴮ w₂ ≤ v₂ =ᴮ F j :=
                le_trans inf_le_left (le_trans hw2 eq_of_eq_pair_right)
              -- w₁ =ᴮ u.func i
              have hw1_ui : ctx4 ⊓ w₁ =ᴮ w₂ ≤ w₁ =ᴮ u.func i :=
                le_trans inf_le_left (le_trans hw1 eq_of_eq_pair_left)
              -- w₂ =ᴮ u.func j
              have hw2_uj : ctx4 ⊓ w₁ =ᴮ w₂ ≤ w₂ =ᴮ u.func j :=
                le_trans inf_le_left (le_trans hw2 eq_of_eq_pair_left)
              -- w₁ =ᴮ w₂
              have hw12 : ctx4 ⊓ w₁ =ᴮ w₂ ≤ w₁ =ᴮ w₂ := inf_le_right
              -- u.func i =ᴮ u.func j via: u.func i =ᴮ w₁ =ᴮ w₂ =ᴮ u.func j
              have h_ui_uj : ctx4 ⊓ w₁ =ᴮ w₂ ≤ u.func i =ᴮ u.func j :=
                bv_trans (bv_symm hw1_ui) (bv_trans hw12 hw2_uj)
              -- F i =ᴮ F j
              have h_Fi_Fj : ctx4 ⊓ w₁ =ᴮ w₂ ≤ F i =ᴮ F j :=
                le_trans h_ui_uj (h_congr i j)
              -- v₁ =ᴮ v₂ via v₁ =ᴮ F i =ᴮ F j =ᴮ v₂ (symm)
              exact bv_trans hv1_Fi (bv_trans h_Fi_Fj (bv_symm hv2_Fj))

-- src/bvm_extras.lean:2041
lemma functionMk_inj_of_inj {u : bSet 𝔹} {F : u.type → bSet 𝔹}
    (h_inj : ∀ i j, i ≠ j → F i =ᴮ F j ≤ ⊥)
    (h_congr : ∀ i j, u.func i =ᴮ u.func j ≤ F i =ᴮ F j) :
    (⊤ : 𝔹) ≤ is_inj (functionMk F h_congr) := by
  -- is_inj f = ⨅ w₁ w₂ v₁ v₂, pair w₁ v₁ ∈ f ⊓ pair w₂ v₂ ∈ f ⊓ v₁ =ᴮ v₂ ⟹ w₁ =ᴮ w₂
  apply le_iInf; intro w₁; apply le_iInf; intro w₂
  apply le_iInf; intro v₁; apply le_iInf; intro v₂
  rw [← deduction, top_inf_eq]
  -- Goal: pair w₁ v₁ ∈ functionMk ⊓ pair w₂ v₂ ∈ functionMk ⊓ v₁ =ᴮ v₂ ≤ w₁ =ᴮ w₂
  have hmem_left : pair w₁ v₁ ∈ᴮ (functionMk F h_congr : bSet 𝔹) ≤
      ⨆ i : u.type, u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i) := by
    simp only [mem_unfold, functionMk_type, functionMk_bval, functionMk_func]; exact le_rfl
  have hmem_right : pair w₂ v₂ ∈ᴮ (functionMk F h_congr : bSet 𝔹) ≤
      ⨆ j : u.type, u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j) := by
    simp only [mem_unfold, functionMk_type, functionMk_bval, functionMk_func]; exact le_rfl
  -- Carry context through double iSup
  calc pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr) ⊓ v₁ =ᴮ v₂
      ≤ (⨆ i, u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
          (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr) ⊓ v₁ =ᴮ v₂) :=
        le_inf (inf_le_left.trans (inf_le_left.trans hmem_left)) le_rfl
    _ ≤ ⨆ i, (u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
          (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr) ⊓ v₁ =ᴮ v₂) :=
        (iSup_inf_eq _ _).le
    _ ≤ w₁ =ᴮ w₂ := by
        apply iSup_le; intro i
        calc (u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
              (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr) ⊓ v₁ =ᴮ v₂)
            ≤ (⨆ j, u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j)) ⊓
                ((u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
                  (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr) ⊓ v₁ =ᴮ v₂)) :=
              le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans hmem_right))) le_rfl
          _ ≤ ⨆ j, (u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j)) ⊓
                ((u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
                  (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr) ⊓ v₁ =ᴮ v₂)) :=
              (iSup_inf_eq _ _).le
          _ ≤ w₁ =ᴮ w₂ := by
              apply iSup_le; intro j
              set ctx5 := (u.bval j ⊓ pair w₂ v₂ =ᴮ pair (u.func j) (F j)) ⊓
                    ((u.bval i ⊓ pair w₁ v₁ =ᴮ pair (u.func i) (F i)) ⊓
                      (pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ⊓ pair w₂ v₂ ∈ᴮ (functionMk F h_congr) ⊓ v₁ =ᴮ v₂))
              -- w₁ =ᴮ u.func i, v₁ =ᴮ F i
              have hw1_ui : ctx5 ≤ w₁ =ᴮ u.func i :=
                inf_le_right.trans (inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_left))
              have hv1_Fi : ctx5 ≤ v₁ =ᴮ F i :=
                inf_le_right.trans (inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_right))
              -- w₂ =ᴮ u.func j, v₂ =ᴮ F j
              have hw2_uj : ctx5 ≤ w₂ =ᴮ u.func j :=
                inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_left)
              have hv2_Fj : ctx5 ≤ v₂ =ᴮ F j :=
                inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_right)
              -- v₁ =ᴮ v₂
              have hv12 : ctx5 ≤ v₁ =ᴮ v₂ :=
                inf_le_right.trans (inf_le_right.trans inf_le_right)
              by_cases h_ij : i = j
              · -- i = j: w₁ =ᴮ u.func i =ᴮ u.func j =ᴮ w₂
                subst h_ij
                exact bv_trans hw1_ui (bv_symm hw2_uj)
              · -- i ≠ j: derive contradiction via F i =ᴮ F j ≤ ⊥
                -- v₁ =ᴮ F i, v₁ =ᴮ v₂, v₂ =ᴮ F j → F i =ᴮ F j
                have hFiFj : ctx5 ≤ F i =ᴮ F j :=
                  bv_trans (bv_symm hv1_Fi) (bv_trans hv12 hv2_Fj)
                have h_bot : ctx5 ≤ ⊥ :=
                  le_trans hFiFj (h_inj i j h_ij)
                exact le_trans h_bot bot_le

-- ============================================================
-- src/bvm_extras.lean:2080-2136: bot_of_mem_self, bot_of_mem_mem
-- ============================================================

-- src/bvm_extras.lean:2080
lemma bot_of_mem_self {x : bSet 𝔹} : (⊤ : 𝔹) ≤ (x ∈ᴮ x ⟹ ⊥) := by
  induction x using bSet.rec' with
  | _ x IH =>
    -- IH : ∀ a : x.type, ⊤ ≤ (x.func a ∈ᴮ x.func a ⟹ ⊥)
    rw [← deduction, top_inf_eq]
    -- Goal: x ∈ x ≤ ⊥
    rw [mem_unfold]; apply iSup_le; intro i
    -- LHS: x.bval i ⊓ x =ᴮ x.func i
    -- From x.bval i: x.func i ∈ x (by mem_mk'')
    -- From x =ᴮ x.func i and x.func i ∈ x: x.func i ∈ x.func i (by subst_congr_mem_right)
    have h_mem : x.bval i ⊓ x =ᴮ x.func i ≤ x.func i ∈ᴮ x :=
      le_trans inf_le_left (mem_mk'' le_rfl)
    have h_self_mem : x.bval i ⊓ x =ᴮ x.func i ≤ x.func i ∈ᴮ x.func i :=
      le_trans (le_inf inf_le_right h_mem) subst_congr_mem_right
    have h_bot_iff : (⊤ : 𝔹) ≤ x.func i ∈ᴮ x.func i ⟹ ⊥ := IH i
    rw [← deduction, top_inf_eq] at h_bot_iff
    exact le_trans h_self_mem h_bot_iff

-- src/bvm_extras.lean:2093
lemma bot_of_mem_self' {x : bSet 𝔹} {Γ} (H : Γ ≤ (x ∈ᴮ x)) : Γ ≤ ⊥ := by
  have h := @bot_of_mem_self 𝔹 _ x
  -- h : ⊤ ≤ x ∈ᴮ x ⟹ ⊥, i.e., ⊤ ⊓ x ∈ᴮ x ≤ ⊥ (by ← deduction)
  calc Γ ≤ ⊤ ⊓ x ∈ᴮ x := le_inf le_top H
    _ ≤ ⊥ := by rwa [← deduction] at h

-- src/bvm_extras.lean:2099
lemma bot_of_zero_eq_one {Γ : 𝔹} (H : Γ ≤ (0 : bSet 𝔹) =ᴮ 1) : Γ ≤ ⊥ := by
  apply bot_of_mem_self'
  -- Need: Γ ≤ 0 ∈ᴮ 0
  -- Since H : Γ ≤ 0 =ᴮ 1, and 0 ∈ᴮ 1, we can rewrite 0 = 1 to get 0 ∈ᴮ 0
  exact bv_rw' H (ϕ := fun z => (0 : bSet 𝔹) ∈ᴮ z)
    (h_congr := B_ext_mem_right) (H_new := zero_mem_one)

-- src/bvm_extras.lean:2110
lemma bot_of_mem_mem (x y : bSet 𝔹) : (⊤ : 𝔹) ≤ ((x ∈ᴮ y ⊓ y ∈ᴮ x) ⟹ ⊥) := by
  induction x using bSet.rec' generalizing y with
  | _ x IHx =>
    induction y using bSet.rec' with
    | _ y IHy =>
      -- IHx : ∀ a' : x.type, ∀ z, ⊤ ≤ (x.func a' ∈ z ⊓ z ∈ x.func a' ⟹ ⊥)
      -- IHy : ∀ a'' : y.type, ⊤ ≤ (x ∈ y.func a'' ⊓ y.func a'' ∈ x ⟹ ⊥)
      rw [← deduction, top_inf_eq]
      -- Goal: x ∈ y ⊓ y ∈ x ≤ ⊥
      -- Unfold x ∈ y and y ∈ x
      rw [mem_unfold (v := y), mem_unfold (v := x)]
      -- x ∈ y = ⨆ a'', y.bval a'' ⊓ x =ᴮ y.func a''
      -- y ∈ x = ⨆ a', x.bval a' ⊓ y =ᴮ x.func a'
      -- (⨆ a'', ...) ⊓ (⨆ a', ...) ≤ ⊥
      calc (⨆ a'' : y.type, y.bval a'' ⊓ x =ᴮ y.func a'') ⊓
            (⨆ a' : x.type, x.bval a' ⊓ y =ᴮ x.func a')
          ≤ ⨆ a'' : y.type, (y.bval a'' ⊓ x =ᴮ y.func a'') ⊓
              (⨆ a' : x.type, x.bval a' ⊓ y =ᴮ x.func a') := (iSup_inf_eq _ _).le
        _ ≤ ⊥ := by
            apply iSup_le; intro a''
            calc (y.bval a'' ⊓ x =ᴮ y.func a'') ⊓
                (⨆ a' : x.type, x.bval a' ⊓ y =ᴮ x.func a')
                ≤ ⨆ a' : x.type, (x.bval a' ⊓ y =ᴮ x.func a') ⊓
                    (y.bval a'' ⊓ x =ᴮ y.func a'') := by
                      rw [inf_comm]; exact (iSup_inf_eq _ _).le
              _ ≤ ⊥ := by
                  apply iSup_le; intro a'
                  -- Context: (x.bval a' ⊓ y =ᴮ x.func a') ⊓ (y.bval a'' ⊓ x =ᴮ y.func a'')
                  -- From x.bval a': x.func a' ∈ x (by mem_mk'')
                  -- From y =ᴮ x.func a' and ... : convert
                  -- We need x.func a' ∈ y.func a'' ⊓ y.func a'' ∈ x.func a'
                  -- Apply IHx a' (y.func a'')
                  have h_IH := IHx a' (y.func a'')
                  rw [← deduction, top_inf_eq] at h_IH
                  apply le_trans _ h_IH
                  -- Need: ctx ≤ x.func a' ∈ y.func a'' ⊓ y.func a'' ∈ x.func a'
                  -- From y =ᴮ x.func a': convert (x ∈ y) to (x ∈ x.func a')
                  -- From x =ᴮ y.func a'': convert (y ∈ x) to (y ∈ y.func a'')
                  -- From x.bval a' ≤ x.func a' ∈ x and y =ᴮ x.func a' → subst
                  refine le_inf ?_ ?_
                  · -- x.func a' ∈ y.func a''
                    -- Have: x =ᴮ y.func a'' (from a''-context, inf_right.trans inf_right)
                    -- Have: x.func a' ∈ x (from a'-context: x.bval a' ≤ x.func a' ∈ x)
                    -- Wait, x.func a' ∈ y.func a'' from... let me think
                    -- We have y.bval a'' ≤ y.func a'' ∈ y (by mem_mk'')
                    -- And x =ᴮ y.func a'' (inf_right.trans inf_right)
                    -- So y.func a'' ∈ y → y.func a'' ∈ x via x =ᴮ y.func a'' (bv_symm + subst)
                    -- Not quite. We need x.func a' ∈ y.func a''.
                    -- From y =ᴮ x.func a' and x.func a' ∈ y... wait
                    -- x.func a' ∈ y by: y.bval a'' ⊓ ... from y and x.func a' ??? No.
                    -- Actually: x.func a' ∈ y iff in context (y =ᴮ x.func a'), (something) ∈ x.func a'
                    -- We have y.bval a'' ≤ y.func a'' ∈ y. And x =ᴮ y.func a''.
                    -- x ∈ y (from original?) but we've unfolded it...
                    -- Let me use: y.bval a'' ⊓ x =ᴮ y.func a'' ≤ x.func a' ∈ y.func a''
                    -- From y =ᴮ x.func a' and y.func a'' ∈ x.func a' (via y.bval a'' ≤ y.func a'' ∈ y and y =ᴮ x.func a')
                    -- Hmm. This approach is getting complicated.
                    -- From IHy a'': ⊤ ≤ x ∈ y.func a'' ⊓ y.func a'' ∈ x ⟹ ⊥
                    -- We need x.func a' ∈ y.func a''.
                    -- Simpler: from y =ᴮ x.func a' and y.func a'' ∈ y → y.func a'' ∈ x.func a'
                    -- And from x =ᴮ y.func a'' and x.func a' ∈ x → x.func a' ∈ y.func a''? No
                    -- Let's be careful:
                    -- ctx = (x.bval a' ⊓ y =ᴮ x.func a') ⊓ (y.bval a'' ⊓ x =ᴮ y.func a'')
                    -- From x.bval a': mem_mk'' → x.func a' ∈ x
                    -- From x =ᴮ y.func a'': subst_congr_mem_right → x.func a' ∈ y.func a''
                    have h1 : (x.bval a' ⊓ y =ᴮ x.func a') ⊓ (y.bval a'' ⊓ x =ᴮ y.func a'') ≤
                        x.func a' ∈ᴮ x :=
                      inf_le_left.trans (inf_le_left.trans (mem_mk'' le_rfl))
                    have h2 : (x.bval a' ⊓ y =ᴮ x.func a') ⊓ (y.bval a'' ⊓ x =ᴮ y.func a'') ≤
                        x =ᴮ y.func a'' := inf_le_right.trans inf_le_right
                    -- x.func a' ∈ x and x =ᴮ y.func a'' → x.func a' ∈ y.func a''
                    exact le_trans (le_inf h2 h1) subst_congr_mem_right
                  · -- y.func a'' ∈ x.func a'
                    -- From y.bval a'': mem_mk'' → y.func a'' ∈ y
                    -- From y =ᴮ x.func a'': subst_congr_mem_right → y.func a'' ∈ x.func a'
                    have h3 : (x.bval a' ⊓ y =ᴮ x.func a') ⊓ (y.bval a'' ⊓ x =ᴮ y.func a'') ≤
                        y.func a'' ∈ᴮ y :=
                      inf_le_right.trans (inf_le_left.trans (mem_mk'' le_rfl))
                    have h4 : (x.bval a' ⊓ y =ᴮ x.func a') ⊓ (y.bval a'' ⊓ x =ᴮ y.func a'') ≤
                        y =ᴮ x.func a' := inf_le_left.trans inf_le_right
                    -- y.func a'' ∈ y and y =ᴮ x.func a' → y.func a'' ∈ x.func a'
                    exact le_trans (le_inf h4 h3) subst_congr_mem_right

-- src/bvm_extras.lean:2131
lemma bot_of_mem_mem' (x y : bSet 𝔹) {Γ} (H : Γ ≤ x ∈ᴮ y) (H' : Γ ≤ y ∈ᴮ x) : Γ ≤ ⊥ := by
  have h : (⊤ : 𝔹) ≤ (x ∈ᴮ y ⊓ y ∈ᴮ x) ⟹ ⊥ := bot_of_mem_mem x y
  calc Γ ≤ ⊤ ⊓ (x ∈ᴮ y ⊓ y ∈ᴮ x) := le_inf le_top (le_inf H H')
    _ ≤ ⊥ := by rwa [← deduction] at h

end extras

-- ============================================================
-- src/bvm_extras.lean:2140-2218: section check (inside bSet namespace)
-- ============================================================

section bSet_check_extras
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]

-- src/bvm_extras.lean:2154
lemma check_powerset_subset_powerset (x : PSet) {Γ : 𝔹} :
    Γ ≤ (check (PSet.powerset x) : bSet 𝔹) ⊆ᴮ (bv_powerset (check x)) := by
  -- For each element s of check (PSet.powerset x), show s ∈ bv_powerset (check x), i.e., s ⊆ check x.
  rw [subset_unfold']
  apply le_iInf; intro z; rw [← deduction]
  -- Goal: Γ ⊓ z ∈ check (PSet.powerset x) ≤ z ∈ bv_powerset (check x) = z ⊆ check x
  rw [mem_powerset_iff]
  -- Extract index p from z ∈ check (PSet.powerset x)
  -- mem_unfold: z ∈ check (PSet.powerset x) = ⨆ p, ⊤ ⊓ z =ᴮ check ((PSet.powerset x).Func p)
  have h_mem : Γ ⊓ z ∈ᴮ (check (PSet.powerset x) : bSet 𝔹) ≤
      ⨆ p : (PSet.powerset x).Type, z =ᴮ check ((PSet.powerset x).Func p) := by
    calc Γ ⊓ z ∈ᴮ (check (PSet.powerset x) : bSet 𝔹)
        ≤ z ∈ᴮ (check (PSet.powerset x) : bSet 𝔹) := inf_le_right
      _ = ⨆ p, ⊤ ⊓ z =ᴮ check ((PSet.powerset x).Func p) := mem_unfold
      _ = ⨆ p, z =ᴮ check ((PSet.powerset x).Func p) := by simp [top_inf_eq]
  -- Carry context through iSup
  apply (le_inf h_mem le_rfl).trans
  apply (iSup_inf_eq _ _).le.trans
  apply iSup_le; intro p
  -- (PSet.powerset x).Func p ⊆ x (since Func p ∈ powerset x)
  have h_sub : (PSet.powerset x).Func p ⊆ x :=
    PSet.mem_powerset.mp (PSet.func_mem _ p)
  -- check ((PSet.powerset x).Func p) ⊆ check x by check_subset
  have h_csub : Γ ≤ check ((PSet.powerset x).Func p) ⊆ᴮ (check x : bSet 𝔹) :=
    check_subset h_sub
  -- z =ᴮ check ((PSet.powerset x).Func p) ⊓ ctx ≤ z ⊆ check x
  -- subst_congr_subset_left: (v ⊆ u) ⊓ (a =ᴮ v) ≤ a ⊆ u
  -- Use: h_csub for check(Func p) ⊆ check x, and inf_le_left for z =ᴮ check(Func p)
  exact le_trans (le_inf (le_trans le_top (check_subset h_sub)) inf_le_left) subst_congr_subset_left

-- src/bvm_extras.lean:2193
lemma check_functions_subset_functions {x y : PSet.{u}} {Γ : 𝔹} :
    Γ ≤ (check (PSet.functions x y) : bSet 𝔹) ⊆ᴮ functions (check x) (check y) := by
  -- For each element w ∈ check (PSet.functions x y), show w ∈ functions (check x) (check y)
  rw [subset_unfold']; apply le_iInf; intro w; rw [← deduction]
  -- w ∈ check (PSet.functions x y) = ⨆ i, w =ᴮ check ((PSet.functions x y).Func i)
  rw [check_mem_as_iSup, inf_iSup_eq']
  apply iSup_le; intro i
  -- i : (PSet.functions x y).Type; (PSet.functions x y).Func i ∈ PSet.functions x y
  have h_mem : (PSet.functions x y).Func i ∈ PSet.functions x y :=
    PSet.func_mem (PSet.functions x y) i
  rw [PSet.mem_functions_iff] at h_mem
  -- check (functions x y).Func i ∈ᴮ functions (check x) (check y)
  have h_in_func : (⊤ : 𝔹) ≤ check ((PSet.functions x y).Func i) ∈ᴮ functions (check x) (check y) :=
    mem_functions_iff.mpr (le_trans le_top (check_is_func h_mem))
  -- Rewrite using w =ᴮ check (Func i)
  exact bv_rw' (H := inf_le_right) (ϕ := fun z => z ∈ᴮ functions (check x) (check y))
    (h_congr := B_ext_mem_left) (H_new := le_trans le_top h_in_func)

-- src/bvm_extras.lean:2203


-- src/bvm_extras.lean:2206
lemma of_nat_inj' {n k : ℕ} (H_neq : n ≠ k) :
    ((of_nat n : bSet 𝔹) =ᴮ of_nat k) = ⊥ :=
  check_bv_eq_bot_of_not_equiv (PSet.ofNat_inj H_neq)

-- src/bvm_extras.lean:2209


-- src/bvm_extras.lean:2215


end bSet_check_extras

-- ============================================================
-- src/bvm_extras.lean:2220-2396: section powerset (inside bSet namespace)
-- ============================================================

section powerset_section
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]
variable (x : bSet 𝔹)

-- src/bvm_extras.lean:2228
-- powerset_injects_F: maps (bv_powerset x).type → (functions x 𝟚).type
-- encodes χ ↦ characteristic function as subset of x × 𝟚
def powerset_injects_F : (bv_powerset x).type → (functions x 𝟚).type :=
  fun χ pr =>
    (x.func pr.1 ∈ᴮ set_of_indicator χ ⊓ ((𝟚 : bSet 𝔹).func pr.2 =ᴮ 0)) ⊔
    (x.func pr.1 ∈ᴮ subset.mk (fun i => (x.func i ∈ᴮ set_of_indicator χ)ᶜ) ⊓
      ((𝟚 : bSet 𝔹).func pr.2 =ᴮ 1))

-- src/bvm_extras.lean:2231
lemma mem_powerset_injects_F_iff {Γ : 𝔹} {χ : x.type → 𝔹} {z : bSet 𝔹} :
    Γ ≤ pair z 0 ∈ᴮ (functions x 𝟚).func (powerset_injects_F x χ) ↔
    Γ ≤ z ∈ᴮ set_of_indicator χ := by
  -- (functions x 𝟚).func (powerset_injects_F x χ) = set_of_indicator (powerset_injects_F x χ)
  -- where u = prod x 𝟚, and .type = x.type × 𝟚.type
  -- (functions x 𝟚).func (powerset_injects_F x χ)
  --   = (bv_powerset (prod x 𝟚)).func (powerset_injects_F x χ)  [by functions_func]
  --   = set_of_indicator (u := prod x 𝟚) (powerset_injects_F x χ)  [definitionally]
  -- The type of the resulting bSet has:
  --   .type = x.type × 𝟚.type
  --   .func (i,j) = (prod x 𝟚).func (i,j) = pair (x.func i) (𝟚.func j)
  --   .bval (i,j) = powerset_injects_F x χ (i,j)
  -- For the iff, use: pair z 0 ∈ F(χ) ↔ z ∈ set_of_indicator χ
  -- where F(χ)(i,j) = (x.func i ∈ set_of_indicator χ ⊓ 𝟚.func j = 0) ⊔ (x.func i ∉ set_of_indicator χ ⊓ 𝟚.func j = 1)
  -- The iff uses that the only indices contributing to pair z 0 are (i, some none) with z =ᴮ x.func i
  -- since 𝟚.func (some none) = 0 and 𝟚.func none = 1, and 0 ≠ 1.
  -- Reduce to indexed iSup form using mem_unfold
  -- The key unfolding: pair z 0 ∈ᴮ (functions x 𝟚).func (powerset_injects_F x χ)
  --   = ⨆ pr, (powerset_injects_F x χ pr) ⊓ pair z 0 =ᴮ pair (x.func pr.1) (𝟚.func pr.2)
  -- This uses functions_func + definitional equality (bv_powerset u).func ξ = set_of_indicator ξ.
  have hFuncs : pair z 0 ∈ᴮ (functions x 𝟚).func (powerset_injects_F x χ) =
      ⨆ pr : x.type × (𝟚 : bSet 𝔹).type, (powerset_injects_F x χ pr) ⊓
        pair z 0 =ᴮ pair (x.func pr.1) ((𝟚 : bSet 𝔹).func pr.2) := by
    rw [functions_func]; rfl
  have hSOI : z ∈ᴮ set_of_indicator χ =
      ⨆ i : x.type, χ i ⊓ z =ᴮ x.func i := by rfl
  constructor
  · intro H
    rw [hFuncs] at H
    -- H : Γ ≤ ⨆ (i,j), powerset_injects_F x χ (i,j) ⊓ pair z 0 =ᴮ pair (x.func i) (𝟚.func j)
    -- Goal: Γ ≤ z ∈ set_of_indicator χ = ⨆ i, χ i ⊓ z =ᴮ x.func i (definitionally)
    apply le_trans H
    apply iSup_le; intro ⟨i, j⟩
    simp only [powerset_injects_F, inf_sup_right]
    apply bv_or_elim
    · -- Left: (x.func i ∈ set_of_indicator χ ⊓ 𝟚.func j =ᴮ 0) ⊓ pair z 0 =ᴮ pair (x.func i) (𝟚.func j)
      --       ≤ z ∈ set_of_indicator χ (definitionally = ⨆ k, χ k ⊓ z =ᴮ x.func k)
      -- From pair_eq_pair_iff: z =ᴮ x.func i, and x.func i ∈ set_of_indicator χ, use bv_rw'
      set ctx₁ := (x.func i ∈ᴮ set_of_indicator χ ⊓ (𝟚 : bSet 𝔹).func j =ᴮ 0) ⊓
          pair z 0 =ᴮ pair (x.func i) ((𝟚 : bSet 𝔹).func j)
      have h_zeq : ctx₁ ≤ z =ᴮ x.func i := (pair_eq_pair_iff.mp inf_le_right).1
      have h_xi_mem : ctx₁ ≤ x.func i ∈ᴮ set_of_indicator χ := inf_le_left.trans inf_le_left
      exact bv_rw' (H := h_zeq) (h_congr := B_ext_mem_left) (H_new := h_xi_mem)
    · -- Right: contradiction 0 =ᴮ 1 from pair eq and 𝟚.func j =ᴮ 1
      set ctx₂ := (x.func i ∈ᴮ subset.mk (fun i_1 => (x.func i_1 ∈ᴮ set_of_indicator χ)ᶜ) ⊓
          (𝟚 : bSet 𝔹).func j =ᴮ 1) ⊓ pair z 0 =ᴮ pair (x.func i) ((𝟚 : bSet 𝔹).func j)
      have h_0eq : ctx₂ ≤ (0 : bSet 𝔹) =ᴮ (𝟚 : bSet 𝔹).func j :=
        (pair_eq_pair_iff.mp inf_le_right).2
      have h_1eq : ctx₂ ≤ (𝟚 : bSet 𝔹).func j =ᴮ 1 := inf_le_left.trans inf_le_right
      exact (bot_of_zero_eq_one (le_trans (le_inf h_0eq h_1eq) bv_eq_trans)).trans bot_le
  · intro H
    -- H : Γ ≤ z ∈ set_of_indicator χ (= ⨆ i, χ i ⊓ z =ᴮ x.func i definitionally)
    -- Use index (i, some none) where j = some none gives 𝟚.func (some none) = 0
    rw [hFuncs]
    apply le_trans H
    apply iSup_le; intro i
    apply le_iSup_of_le (i, (some none : (𝟚 : bSet 𝔹).type))
    unfold powerset_injects_F
    simp only [Prod.fst, Prod.snd]
    apply le_inf
    · -- Left branch of disjunction: x.func i ∈ set_of_indicator χ ⊓ 𝟚.func (some none) =ᴮ 0
      apply le_trans _ le_sup_left
      apply le_inf
      · -- x.func i ∈ set_of_indicator χ: from χ i (inf_le_left) and x.func i =ᴮ x.func i (bv_refl)
        exact le_iSup_of_le i (le_inf inf_le_left bv_refl)
      · -- 𝟚.func (some none) =ᴮ 0: from zero_eq_some_none'
        exact bv_symm zero_eq_some_none'
    · -- pair z 0 =ᴮ pair (x.func i) (𝟚.func (some none))
      exact pair_congr inf_le_right (bv_symm zero_eq_some_none')

-- Helper: under context Γ, if H_ba : χ_b ⊆ χ_a, then compl_a ⊆ compl_b (pointwise under Γ)
private lemma subset_mk_compl_of_subset {x : bSet 𝔹} {χ_a χ_b : x.type → 𝔹} {Γ : 𝔹}
    (H_ba : Γ ≤ set_of_indicator χ_b ⊆ᴮ set_of_indicator χ_a) :
    Γ ≤ subset.mk (fun i => (x.func i ∈ᴮ set_of_indicator χ_a)ᶜ) ⊆ᴮ
        subset.mk (fun i => (x.func i ∈ᴮ set_of_indicator χ_b)ᶜ) := by
  rw [subset_unfold]
  apply le_iInf; intro k'; rw [← deduction]
  -- Goal: Γ ⊓ (compl_a(k') ⊓ x.bval k') ≤ x.func k' ∈ subset.mk compl_b
  -- = Γ ⊓ ((x.func k' ∈ χ_a)ᶜ ⊓ x.bval k') ≤ ⨆ k'', x.func k' =ᴮ x.func k'' ⊓ ((x.func k'' ∈ χ_b)ᶜ ⊓ x.bval k'')
  rw [mem_subset.mk_iff]
  apply le_iSup_of_le k'
  apply le_inf (le_trans inf_le_right (le_trans inf_le_left bv_refl))
  apply le_inf
  · -- (x.func k' ∈ χ_a)ᶜ ≤ (x.func k' ∈ χ_b)ᶜ under context Γ ⊓ ((x.func k' ∈ χ_a)ᶜ ⊓ x.bval k')
    -- Context includes Γ, so H_ba applies.
    -- Use: A ≤ Bᶜ ↔ A ⊓ B ≤ ⊥ (via bv_absurd or le_compl_iff)
    rw [← imp_bot, ← deduction]
    -- Goal: Γ ⊓ ((x.func k' ∈ χ_a)ᶜ ⊓ x.bval k') ⊓ (x.func k' ∈ χ_b) ≤ ⊥
    apply bv_absurd (x.func k' ∈ᴮ set_of_indicator χ_a)
    · -- Γ ⊓ ((x.func k' ∈ χ_a)ᶜ ⊓ x.bval k') ⊓ x.func k' ∈ χ_b ≤ x.func k' ∈ χ_a
      -- via H_ba : Γ ≤ χ_b ⊆ χ_a
      exact mem_of_mem_subset (le_trans (le_trans inf_le_left inf_le_left) H_ba) inf_le_right
    · -- Γ ⊓ ((x.func k' ∈ χ_a)ᶜ ⊓ x.bval k') ⊓ (x.func k' ∈ χ_b) ≤ (x.func k' ∈ χ_a)ᶜ
      exact inf_le_left.trans (inf_le_right.trans inf_le_left)
  · exact inf_le_right.trans inf_le_right

-- src/bvm_extras.lean:2249
lemma powerset_injects_F_ext : ∀ (χ₁ χ₂ : (bv_powerset x).type) {Γ : 𝔹},
    Γ ≤ (bv_powerset x).func χ₁ =ᴮ (bv_powerset x).func χ₂ →
    Γ ≤ (functions x 𝟚).func (powerset_injects_F x χ₁) =ᴮ
        (functions x 𝟚).func (powerset_injects_F x χ₂) := by
  intro χ₁ χ₂ Γ H
  have H₁ : Γ ≤ set_of_indicator χ₁ ⊆ᴮ set_of_indicator χ₂ :=
    le_trans H (le_trans (le_of_eq eq_iff_subset_subset) inf_le_left)
  have H₂ : Γ ≤ set_of_indicator χ₂ ⊆ᴮ set_of_indicator χ₁ :=
    le_trans H (le_trans (le_of_eq eq_iff_subset_subset) inf_le_right)
  -- Prove both subset directions using a helper
  suffices helper : ∀ (χ_a χ_b : (bv_powerset x).type),
      Γ ≤ set_of_indicator χ_a ⊆ᴮ set_of_indicator χ_b →
      Γ ≤ set_of_indicator χ_b ⊆ᴮ set_of_indicator χ_a →
      Γ ≤ set_of_indicator (powerset_injects_F x χ_a) ⊆ᴮ
          set_of_indicator (powerset_injects_F x χ_b) by
    rw [eq_iff_subset_subset]
    exact le_inf (helper χ₁ χ₂ H₁ H₂) (helper χ₂ χ₁ H₂ H₁)
  intro χ_a χ_b H_ab H_ba
  -- Need: subset.mk F(χ_a) ⊆ subset.mk F(χ_b)
  -- For each index (k, l), F(χ_a)(k,l) ≤ F(χ_b)(k,l) under context Γ
  -- F(χ)(k,l) = (x.func k ∈ χ ⊓ 𝟚.func l =ᴮ 0) ⊔ (x.func k ∈ compl_χ ⊓ 𝟚.func l =ᴮ 1)
  -- Left branch: x.func k ∈ χ_a → x.func k ∈ χ_b via H_ab
  -- Right branch: x.func k ∈ compl_χ_a → x.func k ∈ compl_χ_b via H_ba (via subset_mk_compl_of_subset)
  have h_compl_sub : Γ ≤ subset.mk (fun i => (x.func i ∈ᴮ set_of_indicator χ_a)ᶜ) ⊆ᴮ
      subset.mk (fun i => (x.func i ∈ᴮ set_of_indicator χ_b)ᶜ) :=
    subset_mk_compl_of_subset H_ba
  rw [subset_unfold]
  apply le_iInf; intro ⟨k, l⟩; rw [← deduction]
  apply le_iSup_of_le (k, l)
  apply le_inf _ bv_refl
  show Γ ⊓ ((x.func k ∈ᴮ set_of_indicator χ_a ⊓ ((𝟚 : bSet 𝔹).func l =ᴮ 0)) ⊔
    (x.func k ∈ᴮ subset.mk (fun i => (x.func i ∈ᴮ set_of_indicator χ_a)ᶜ) ⊓
      ((𝟚 : bSet 𝔹).func l =ᴮ 1))) ≤
    (x.func k ∈ᴮ set_of_indicator χ_b ⊓ ((𝟚 : bSet 𝔹).func l =ᴮ 0)) ⊔
    (x.func k ∈ᴮ subset.mk (fun i => (x.func i ∈ᴮ set_of_indicator χ_b)ᶜ) ⊓
      ((𝟚 : bSet 𝔹).func l =ᴮ 1))
  rw [inf_sup_left]
  apply bv_or_elim
  · -- Left: Γ ⊓ (x.func k ∈ χ_a ⊓ 𝟚.func l =ᴮ 0) ≤ (x.func k ∈ χ_b ⊓ ...) ⊔ ...
    apply le_sup_left.trans'
    apply le_inf
    · exact mem_of_mem_subset (le_trans inf_le_left H_ab) (inf_le_right.trans inf_le_left)
    · exact inf_le_right.trans inf_le_right
  · -- Right: Γ ⊓ (x.func k ∈ compl_a ⊓ 𝟚.func l =ᴮ 1) ≤ ... ⊔ (x.func k ∈ compl_b ⊓ ...)
    apply le_sup_right.trans'
    apply le_inf
    · -- x.func k ∈ compl_a → x.func k ∈ compl_b using h_compl_sub
      exact mem_of_mem_subset (le_trans inf_le_left h_compl_sub) (inf_le_right.trans inf_le_left)
    · exact inf_le_right.trans inf_le_right

-- src/bvm_extras.lean:2301
lemma powerset_injects_F_subset_prod {χ : x.type → 𝔹} {Γ : 𝔹}
    (H_le : Γ ≤ set_of_indicator χ ⊆ᴮ x) :
    Γ ≤ (bv_powerset (prod x 𝟚)).func (powerset_injects_F x χ) ⊆ᴮ prod x 𝟚 := by
  -- (bv_powerset (prod x 𝟚)).func F(χ) = set_of_indicator F(χ) definitionally
  -- Use subset_unfold to show ∀ pr, F(χ)(pr) ⟹ pair (x.func pr.1) (𝟚.func pr.2) ∈ prod x 𝟚
  rw [show (bv_powerset (prod x 𝟚)).func (powerset_injects_F x χ) =
      set_of_indicator (u := prod x 𝟚) (powerset_injects_F x χ) from rfl]
  rw [subset_unfold]
  apply le_iInf; intro ⟨i, j⟩; rw [← deduction]
  -- goal: Γ ⊓ powerset_injects_F x χ (i,j) ≤ pair (x.func i) (𝟚.func j) ∈ prod x 𝟚
  -- From F(χ)(i,j), get x.func i ∈ x via H_le or subset.mk_subset
  have hxi_mem_x : Γ ⊓ powerset_injects_F x χ (i, j) ≤ x.func i ∈ᴮ x := by
    simp only [powerset_injects_F]
    rw [inf_sup_left]
    apply bv_or_elim
    · -- Left: Γ ⊓ (x.func i ∈ set_of_indicator χ ⊓ ...) ≤ x.func i ∈ x
      exact mem_of_mem_subset (le_trans inf_le_left H_le) (inf_le_right.trans inf_le_left)
    · -- Right: Γ ⊓ (x.func i ∈ subset.mk (...) ⊓ ...) ≤ x.func i ∈ x
      exact mem_of_mem_subset (le_trans le_top subset.mk_subset) (inf_le_right.trans inf_le_left)
  have htwo_mem : Γ ⊓ powerset_injects_F x χ (i, j) ≤ (𝟚 : bSet 𝔹).func j ∈ᴮ (𝟚 : bSet 𝔹) :=
    @mem_check_of_mem 𝔹 _ (PSet.ofNat 2) j (Γ := Γ ⊓ powerset_injects_F x χ (i, j))
  exact prod_mem hxi_mem_x htwo_mem

-- src/bvm_extras.lean:2318
lemma powerset_injects_F_mem : ∀ (i : (bv_powerset x).type) {Γ : 𝔹},
    Γ ≤ (bv_powerset x).bval i →
    Γ ≤ (functions x 𝟚).bval (powerset_injects_F x i) ∧ Γ ≤ (⊤ : 𝔹) := by
  intro χ Γ H_le
  -- (bv_powerset x).bval χ = set_of_indicator χ ⊆ x
  change Γ ≤ set_of_indicator χ ⊆ᴮ x at H_le
  refine ⟨?_, le_top⟩
  -- (functions x 𝟚).bval (powerset_injects_F x χ) = is_function x 𝟚 F(χ)
  simp only [functions_bval]
  -- is_function x 𝟚 F(χ) = is_func' x 𝟚 F(χ) ⊓ F(χ) ⊆ prod x 𝟚
  refine le_inf (le_inf ?_ ?_) ?_
  · -- is_func F(χ): for any pair w₁ v₁ and w₂ v₂ in F(χ) with w₁ = w₂, deduce v₁ = v₂
    -- F(χ)(i,j) = (x.func i ∈ χ ⊓ 𝟚.func j =ᴮ 0) ⊔ (x.func i ∉ χ ⊓ 𝟚.func j =ᴮ 1)
    -- Helper: membership in F(χ) unfolds to ⊔ pr, F(χ)(pr) ⊓ pair_eq
    have hF_mem : ∀ (w v : bSet 𝔹), pair w v ∈ᴮ (bv_powerset (prod x 𝟚)).func (powerset_injects_F x χ) ≤
        ⨆ pr : (prod x 𝟚).type, powerset_injects_F x χ pr ⊓ pair w v =ᴮ (prod x 𝟚).func pr := by
      intro w v
      change pair w v ∈ᴮ set_of_indicator (u := prod x 𝟚) (powerset_injects_F x χ) ≤ _
      simp only [mem_unfold, set_of_indicator_bval, set_of_indicator_func]
      exact le_refl _
    apply le_iInf; intro w₁; apply le_iInf; intro w₂
    apply le_iInf; intro v₁; apply le_iInf; intro v₂
    rw [← deduction, ← deduction]
    -- Carry context through first membership iSup
    -- First, extract pair w₁ v₁ ∈ F(χ) from the context Γ ⊓ (M₁ ⊓ M₂) ⊓ w₁=w₂
    apply (le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans (hF_mem w₁ v₁)))) le_rfl).trans
    apply (iSup_inf_eq _ _).le.trans; apply iSup_le; intro pr₁; obtain ⟨i₁, j₁⟩ := pr₁
    simp only [prod_func, powerset_injects_F, Prod.fst, Prod.snd]
    -- Carry context through second membership iSup
    -- Now extract pair w₂ v₂ ∈ F(χ) from the nested context
    apply (le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans
      (inf_le_right.trans (hF_mem w₂ v₂))))) le_rfl).trans
    apply (iSup_inf_eq _ _).le.trans; apply iSup_le; intro pr₂; obtain ⟨i₂, j₂⟩ := pr₂
    simp only [prod_func, powerset_injects_F, Prod.fst, Prod.snd]
    -- After the two iSup carries + simp, the context has structure:
    -- (disjunction₂ ⊓ pair_eq₂) ⊓ ((disjunction₁ ⊓ pair_eq₁) ⊓ (Γ ⊓ (M₁ ⊓ M₂) ⊓ w₁=w₂))
    -- Name it:
    set ctx2 := ((x.func i₂ ∈ᴮ set_of_indicator χ ⊓ ((𝟚 : bSet 𝔹).func j₂ =ᴮ 0)) ⊔
          (x.func i₂ ∈ᴮ subset.mk (fun k => (x.func k ∈ᴮ set_of_indicator χ)ᶜ) ⊓
            ((𝟚 : bSet 𝔹).func j₂ =ᴮ 1))) ⊓
        pair w₂ v₂ =ᴮ pair (x.func i₂) ((𝟚 : bSet 𝔹).func j₂) ⊓
      (((x.func i₁ ∈ᴮ set_of_indicator χ ⊓ ((𝟚 : bSet 𝔹).func j₁ =ᴮ 0)) ⊔
          (x.func i₁ ∈ᴮ subset.mk (fun k => (x.func k ∈ᴮ set_of_indicator χ)ᶜ) ⊓
            ((𝟚 : bSet 𝔹).func j₁ =ᴮ 1))) ⊓
        pair w₁ v₁ =ᴮ pair (x.func i₁) ((𝟚 : bSet 𝔹).func j₁) ⊓
        (Γ ⊓ (pair w₁ v₁ ∈ᴮ (bv_powerset (prod x 𝟚)).func (powerset_injects_F x χ) ⊓
                pair w₂ v₂ ∈ᴮ (bv_powerset (prod x 𝟚)).func (powerset_injects_F x χ)) ⊓
          w₁ =ᴮ w₂))
    -- Access paths in ctx2:
    -- disjunction₂ = inf_le_left.trans inf_le_left
    -- pair_eq₂ = inf_le_left.trans inf_le_right
    -- disjunction₁ = inf_le_right.trans inf_le_left.trans inf_le_left
    -- pair_eq₁ = inf_le_right.trans inf_le_left.trans inf_le_right
    -- w₁=w₂ = inf_le_right.trans inf_le_right.trans inf_le_right
    have hF2 : ctx2 ≤ (x.func i₂ ∈ᴮ set_of_indicator χ ⊓ (𝟚 : bSet 𝔹).func j₂ =ᴮ 0) ⊔
        (x.func i₂ ∈ᴮ subset.mk (fun k => (x.func k ∈ᴮ set_of_indicator χ)ᶜ) ⊓
          (𝟚 : bSet 𝔹).func j₂ =ᴮ 1) :=
      inf_le_left.trans inf_le_left
    have hw2xi2 : ctx2 ≤ w₂ =ᴮ x.func i₂ :=
      inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_left)
    have hv2j2 : ctx2 ≤ v₂ =ᴮ (𝟚 : bSet 𝔹).func j₂ :=
      inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_right)
    have hF1 : ctx2 ≤ (x.func i₁ ∈ᴮ set_of_indicator χ ⊓ (𝟚 : bSet 𝔹).func j₁ =ᴮ 0) ⊔
        (x.func i₁ ∈ᴮ subset.mk (fun k => (x.func k ∈ᴮ set_of_indicator χ)ᶜ) ⊓
          (𝟚 : bSet 𝔹).func j₁ =ᴮ 1) :=
      inf_le_right.trans (inf_le_left.trans inf_le_left)
    have hw1xi1 : ctx2 ≤ w₁ =ᴮ x.func i₁ :=
      inf_le_right.trans (inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_left))
    have hv1j1 : ctx2 ≤ v₁ =ᴮ (𝟚 : bSet 𝔹).func j₁ :=
      inf_le_right.trans (inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_right))
    have hw12 : ctx2 ≤ w₁ =ᴮ w₂ :=
      inf_le_right.trans (inf_le_right.trans inf_le_right)
    -- x.func i₁ =ᴮ x.func i₂ from w₁=xi₁, w₁=w₂, w₂=xi₂
    have hxi1xi2 : ctx2 ≤ x.func i₁ =ᴮ x.func i₂ :=
      le_trans (le_inf (bv_symm hw1xi1) (le_trans (le_inf hw12 hw2xi2) bv_eq_trans)) bv_eq_trans
    -- Helper to extract (x.func i ∉ χ) from subset.mk membership
    have subset_mk_to_compl : ∀ (i : x.type) {Δ : 𝔹},
        Δ ≤ x.func i ∈ᴮ subset.mk (fun k => (x.func k ∈ᴮ set_of_indicator χ)ᶜ) →
        Δ ≤ (x.func i ∈ᴮ set_of_indicator χ)ᶜ := by
      intro i Δ h
      rw [mem_subset.mk_iff] at h
      apply h.trans; apply iSup_le; intro k
      -- Goal: x.func i =ᴮ x.func k ⊓ ((x.func k ∈ χ)ᶜ ⊓ x.bval k) ≤ (x.func i ∈ χ)ᶜ
      -- Use bv_rw': from x.func i =ᴮ x.func k and (x.func k ∈ χ)ᶜ, get (x.func i ∈ χ)ᶜ
      exact bv_rw' (H := inf_le_left)
        (h_congr := B_ext_neg (h := B_ext_mem_left (y := set_of_indicator χ)))
        (H_new := inf_le_right.trans inf_le_left)
    -- Case split on which branch of F(χ)(i₁,j₁)
    apply le_trans (le_inf le_rfl hF1); apply bv_or_elim_right
    · -- Case L₁: x.func i₁ ∈ χ ⊓ 𝟚.func j₁ =ᴮ 0
      set ctxL₁ := ctx2 ⊓ (x.func i₁ ∈ᴮ set_of_indicator χ ⊓ (𝟚 : bSet 𝔹).func j₁ =ᴮ 0)
      have hmem1 : ctxL₁ ≤ x.func i₁ ∈ᴮ set_of_indicator χ := inf_le_right.trans inf_le_left
      have hj1_0 : ctxL₁ ≤ (𝟚 : bSet 𝔹).func j₁ =ᴮ 0 := inf_le_right.trans inf_le_right
      apply le_trans (le_inf le_rfl (inf_le_left.trans hF2)); apply bv_or_elim_right
      · -- Case LL: x.func i₂ ∈ χ ⊓ 𝟚.func j₂ =ᴮ 0
        -- v₁ =ᴮ 𝟚.func j₁ =ᴮ 0 =ᴮ 𝟚.func j₂ =ᴮ v₂
        have hj2_0 : ctxL₁ ⊓ (x.func i₂ ∈ᴮ set_of_indicator χ ⊓ (𝟚 : bSet 𝔹).func j₂ =ᴮ 0) ≤
            (𝟚 : bSet 𝔹).func j₂ =ᴮ 0 := inf_le_right.trans inf_le_right
        set ctxLL := ctxL₁ ⊓ (x.func i₂ ∈ᴮ set_of_indicator χ ⊓ (𝟚 : bSet 𝔹).func j₂ =ᴮ 0)
        -- v₁ =ᴮ 𝟚.func j₁: inf_le_left.trans (inf_le_left.trans hv1j1)
        -- 𝟚.func j₁ =ᴮ 0: inf_le_left.trans hj1_0
        -- 0 =ᴮ 𝟚.func j₂: bv_symm hj2_0
        -- v₂ =ᴮ 𝟚.func j₂: inf_le_left.trans (inf_le_left.trans hv2j2)
        exact le_trans
          (le_inf
            (le_trans (le_inf (inf_le_left.trans (inf_le_left.trans hv1j1))
              (inf_le_left.trans hj1_0)) bv_eq_trans)
            (le_trans (le_inf (bv_symm hj2_0)
              (bv_symm (inf_le_left.trans (inf_le_left.trans hv2j2)))) bv_eq_trans))
          bv_eq_trans
      · -- Case LR: x.func i₁ ∈ χ but x.func i₂ ∉ χ — contradiction via x.func i₁ =ᴮ x.func i₂
        set ctxLR := ctxL₁ ⊓ (x.func i₂ ∈ᴮ subset.mk (fun k => (x.func k ∈ᴮ set_of_indicator χ)ᶜ) ⊓
            (𝟚 : bSet 𝔹).func j₂ =ᴮ 1)
        have hnot2_chi : ctxLR ≤ (x.func i₂ ∈ᴮ set_of_indicator χ)ᶜ :=
          subset_mk_to_compl i₂ (inf_le_right.trans inf_le_left)
        -- x.func i₁ =ᴮ x.func i₂, x.func i₁ ∈ χ → x.func i₂ ∈ χ
        have h_xi_lr : ctxLR ≤ x.func i₁ =ᴮ x.func i₂ :=
          inf_le_left.trans (inf_le_left.trans hxi1xi2)
        have hmem2_chi : ctxLR ≤ x.func i₂ ∈ᴮ set_of_indicator χ :=
          bv_rw' (H := bv_symm h_xi_lr)
            (h_congr := B_ext_mem_left) (H_new := inf_le_left.trans hmem1)
        exact le_trans (le_inf hmem2_chi hnot2_chi)
          (le_of_eq inf_compl_eq_bot |>.trans bot_le)
    · -- Case R₁: x.func i₁ ∉ χ ⊓ 𝟚.func j₁ =ᴮ 1
      set ctxR₁ := ctx2 ⊓ (x.func i₁ ∈ᴮ subset.mk (fun k => (x.func k ∈ᴮ set_of_indicator χ)ᶜ) ⊓
          (𝟚 : bSet 𝔹).func j₁ =ᴮ 1)
      have hnot1_chi : ctxR₁ ≤ (x.func i₁ ∈ᴮ set_of_indicator χ)ᶜ :=
        subset_mk_to_compl i₁ (inf_le_right.trans inf_le_left)
      have hj1_1 : ctxR₁ ≤ (𝟚 : bSet 𝔹).func j₁ =ᴮ 1 := inf_le_right.trans inf_le_right
      apply le_trans (le_inf le_rfl (inf_le_left.trans hF2)); apply bv_or_elim_right
      · -- Case RL: x.func i₂ ∈ χ but x.func i₁ ∉ χ — contradiction via x.func i₁ =ᴮ x.func i₂
        set ctxRL := ctxR₁ ⊓ (x.func i₂ ∈ᴮ set_of_indicator χ ⊓ (𝟚 : bSet 𝔹).func j₂ =ᴮ 0)
        have hmem2 : ctxRL ≤ x.func i₂ ∈ᴮ set_of_indicator χ := inf_le_right.trans inf_le_left
        -- x.func i₁ =ᴮ x.func i₂, x.func i₁ ∉ χ but x.func i₂ ∈ χ → x.func i₁ ∈ χ — contradiction
        have h_xi_rl : ctxRL ≤ x.func i₁ =ᴮ x.func i₂ :=
          inf_le_left.trans (inf_le_left.trans hxi1xi2)
        have hmem2_via_i1 : ctxRL ≤ x.func i₁ ∈ᴮ set_of_indicator χ :=
          bv_rw' (H := h_xi_rl)
            (h_congr := B_ext_mem_left) (H_new := hmem2)
        exact le_trans (le_inf hmem2_via_i1 (inf_le_left.trans hnot1_chi))
          (le_of_eq inf_compl_eq_bot |>.trans bot_le)
      · -- Case RR: x.func i₂ ∉ χ ⊓ 𝟚.func j₂ =ᴮ 1
        -- v₁ =ᴮ 𝟚.func j₁ =ᴮ 1 =ᴮ 𝟚.func j₂ =ᴮ v₂
        have hj2_1 : ctxR₁ ⊓ (x.func i₂ ∈ᴮ subset.mk (fun k => (x.func k ∈ᴮ set_of_indicator χ)ᶜ) ⊓
              (𝟚 : bSet 𝔹).func j₂ =ᴮ 1) ≤
            (𝟚 : bSet 𝔹).func j₂ =ᴮ 1 := inf_le_right.trans inf_le_right
        set ctxRR := ctxR₁ ⊓ (x.func i₂ ∈ᴮ subset.mk (fun k => (x.func k ∈ᴮ set_of_indicator χ)ᶜ) ⊓
            (𝟚 : bSet 𝔹).func j₂ =ᴮ 1)
        exact le_trans
          (le_inf
            (le_trans (le_inf (inf_le_left.trans (inf_le_left.trans hv1j1))
              (inf_le_left.trans hj1_1)) bv_eq_trans)
            (le_trans (le_inf (bv_symm hj2_1)
              (bv_symm (inf_le_left.trans (inf_le_left.trans hv2j2)))) bv_eq_trans))
          bv_eq_trans
  · -- is_total x 𝟚 F(χ): every element of x has image in 𝟚
    rw [is_total_iff_is_total']
    apply le_iInf; intro i; rw [← deduction]
    -- ctx₀ = Γ ⊓ x.bval i; case split on x.func i ∈ set_of_indicator χ
    have h_split : Γ ⊓ x.bval i ≤
        (Γ ⊓ x.bval i) ⊓ x.func i ∈ᴮ set_of_indicator χ ⊔
        (Γ ⊓ x.bval i) ⊓ (x.func i ∈ᴮ set_of_indicator χ)ᶜ := by
      rw [← inf_sup_left]; simp [sup_compl_eq_top]
    apply le_trans h_split; apply bv_or_elim
    · -- YES: x.func i ∈ χ, send to j = some none (giving 0 = 𝟚.func (some none))
      set ctx_iS := (Γ ⊓ x.bval i) ⊓ x.func i ∈ᴮ set_of_indicator χ
      have hbval : ctx_iS ≤ x.bval i := inf_le_left.trans inf_le_right
      have hmem_chi : ctx_iS ≤ x.func i ∈ᴮ set_of_indicator χ := inf_le_right
      apply le_iSup_of_le (some none)
      -- 𝟚.bval (some none) = ⊤ for check types
      refine le_inf le_top ?_
      -- pair (x.func i) (𝟚.func (some none)) ∈ F(χ)
      -- F(χ) = set_of_indicator (u := prod x 𝟚) (powerset_injects_F x χ) definitionally
      -- Use change to rewrite to set_of_indicator form for simp to work
      change ctx_iS ≤ pair (x.func i) ((𝟚 : bSet 𝔹).func (some none)) ∈ᴮ
          set_of_indicator (u := prod x 𝟚) (powerset_injects_F x χ)
      rw [mem_unfold]
      apply le_iSup_of_le (i, some none)
      simp only [set_of_indicator_bval, set_of_indicator_func, prod_func, prod_bval, powerset_injects_F,
        check_bval_top, inf_top_eq, Prod.fst, Prod.snd]
      -- Goal: ctx_iS ≤ powerset_injects_F x χ (i, some none) ⊓ pair (x.func i) (𝟚.func (some none)) =ᴮ pair (x.func i) (𝟚.func (some none))
      refine le_inf ?_ bv_refl
      apply bv_or_left
      exact le_inf hmem_chi bv_refl
    · -- NO: x.func i ∉ χ, send to j = none (giving 1 = 𝟚.func none)
      set ctx_iN := (Γ ⊓ x.bval i) ⊓ (x.func i ∈ᴮ set_of_indicator χ)ᶜ
      have hbval : ctx_iN ≤ x.bval i := inf_le_left.trans inf_le_right
      have hnot_chi : ctx_iN ≤ (x.func i ∈ᴮ set_of_indicator χ)ᶜ := inf_le_right
      apply le_iSup_of_le none
      refine le_inf le_top ?_
      change ctx_iN ≤ pair (x.func i) ((𝟚 : bSet 𝔹).func none) ∈ᴮ
          set_of_indicator (u := prod x 𝟚) (powerset_injects_F x χ)
      rw [mem_unfold]
      apply le_iSup_of_le (i, none)
      simp only [set_of_indicator_bval, set_of_indicator_func, prod_func, prod_bval, powerset_injects_F,
        check_bval_top, inf_top_eq, Prod.fst, Prod.snd]
      refine le_inf ?_ bv_refl
      apply bv_or_right
      -- Need: x.func i ∈ subset.mk (fun k => (x.func k ∈ set_of_indicator χ)ᶜ) ⊓ 𝟚.func none =ᴮ 1
      refine le_inf ?_ bv_refl
      -- x.func i ∈ subset.mk (fun k => (x.func k ∈ set_of_indicator χ)ᶜ)
      rw [mem_subset.mk_iff]
      apply le_iSup_of_le i
      -- Goal: ctx_iN ≤ x.func i =ᴮ x.func i ⊓ ((x.func i ∈ set_of_indicator χ)ᶜ ⊓ x.bval i)
      exact le_inf bv_refl (le_inf hnot_chi hbval)
  · -- F(χ) ⊆ prod x 𝟚
    exact @powerset_injects_F_subset_prod 𝔹 _ x χ Γ H_le

-- src/bvm_extras.lean:2377
lemma powerset_injects_F_inj : ∀ (i j : (bv_powerset x).type) {Γ : 𝔹},
    Γ ≤ (functions x 𝟚).func (powerset_injects_F x i) =ᴮ
        (functions x 𝟚).func (powerset_injects_F x j) →
    Γ ≤ (bv_powerset x).func i =ᴮ (bv_powerset x).func j := by
  intro i j Γ H
  -- (bv_powerset x).func i = set_of_indicator (u := x) i definitionally
  -- Use mem_ext: show set_of_indicator i =ᴮ set_of_indicator j via mutual subset
  -- Translating via mem_powerset_injects_F_iff: z ∈ set_of_indicator i ↔ pair z 0 ∈ F(i)
  apply mem_ext
  · -- ∀ z, z ∈ (bv_powerset x).func i → z ∈ (bv_powerset x).func j
    apply le_iInf; intro z; rw [← deduction]
    -- goal: Γ ⊓ z ∈ (bv_powerset x).func i ≤ z ∈ (bv_powerset x).func j
    show Γ ⊓ z ∈ᴮ set_of_indicator i ≤ z ∈ᴮ set_of_indicator j
    -- Use mem_powerset_injects_F_iff for both directions
    have hFi : Γ ⊓ z ∈ᴮ set_of_indicator i ≤ pair z 0 ∈ᴮ (functions x 𝟚).func (powerset_injects_F x i) :=
      (mem_powerset_injects_F_iff (x := x) (χ := i)).mpr inf_le_right
    have hFi_to_Fj : Γ ⊓ z ∈ᴮ set_of_indicator i ≤ pair z 0 ∈ᴮ (functions x 𝟚).func (powerset_injects_F x j) :=
      bv_rw'' (H := le_trans inf_le_left H) hFi B_ext_mem_right
    exact (mem_powerset_injects_F_iff (x := x) (χ := j)).mp hFi_to_Fj
  · -- ∀ z, z ∈ (bv_powerset x).func j → z ∈ (bv_powerset x).func i
    apply le_iInf; intro z; rw [← deduction]
    show Γ ⊓ z ∈ᴮ set_of_indicator j ≤ z ∈ᴮ set_of_indicator i
    have hFj : Γ ⊓ z ∈ᴮ set_of_indicator j ≤ pair z 0 ∈ᴮ (functions x 𝟚).func (powerset_injects_F x j) :=
      (mem_powerset_injects_F_iff (x := x) (χ := j)).mpr inf_le_right
    have hFj_to_Fi : Γ ⊓ z ∈ᴮ set_of_indicator j ≤ pair z 0 ∈ᴮ (functions x 𝟚).func (powerset_injects_F x i) :=
      bv_rw'' (H := le_trans inf_le_left (bv_symm H)) hFj B_ext_mem_right
    exact (mem_powerset_injects_F_iff (x := x) (χ := i)).mp hFj_to_Fi

-- src/bvm_extras.lean:2387
noncomputable def powerset_injects_f : bSet 𝔹 :=
  functionMk' (powerset_injects_F x) (fun _ => ⊤)
    (powerset_injects_F_ext x) (powerset_injects_F_mem x)

-- src/bvm_extras.lean:2389
lemma powerset_injects_into_functions {Γ : 𝔹} :
    Γ ≤ injects_into (bv_powerset x) (functions x 𝟚) :=
  le_iSup_of_le (powerset_injects_f x)
    (le_inf (is_func'_of_is_function (functionMk'_is_function _ _ _ _))
            (functionMk'_is_inj _ _ _ _ (powerset_injects_F_inj x)))

end powerset_section

-- ============================================================
-- src/bvm_extras.lean:2212: check_succ_eq_succ_check (needed by omega_is_omega)
-- ============================================================

-- src/bvm_extras.lean:2212
lemma check_succ_eq_succ_check {n : ℕ} {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹] :
    (of_nat (n.succ) : bSet 𝔹) = succ (of_nat n) := by
  -- of_nat m = check (PSet.ofNat m), succ = insert1
  simp only [of_nat, succ]
  -- check (PSet.ofNat (n+1)) = check (PSet.succ_ord (PSet.ofNat n)) = check (PSet.insert ... ...)
  -- = insert1 (check (PSet.ofNat n)) (check (PSet.ofNat n))
  have h : PSet.ofNat n.succ = PSet.insert (PSet.ofNat n) (PSet.ofNat n) := by
    rw [Nat.succ_eq_add_one, PSet.ofNat_succ]; rfl
  conv_lhs => rw [h]
  exact check_insert (PSet.ofNat n) (PSet.ofNat n)

-- ============================================================
-- src/bvm_extras.lean:2398-2747: section ordinals
-- ============================================================

section ordinals
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]

-- src/bvm_extras.lean:2401


-- src/bvm_extras.lean:2403


-- src/bvm_extras.lean:2405


-- src/bvm_extras.lean:2408
@[reducible] def ewo (x : bSet 𝔹) : 𝔹 := epsilon_well_orders x

-- src/bvm_extras.lean:2410


-- src/bvm_extras.lean:2413
lemma epsilon_dichotomy (x y z : bSet 𝔹) :
    epsilon_well_orders x ≤ y ∈ᴮ x ⟹ (z ∈ᴮ x ⟹ (y =ᴮ z ⊔ y ∈ᴮ z ⊔ z ∈ᴮ y)) := by
  unfold epsilon_well_orders
  rw [← deduction, ← deduction]
  -- Goal: epsilon_well_orders x ⊓ y ∈ x ⊓ z ∈ x ≤ y =ᴮ z ⊔ y ∈ z ⊔ z ∈ y
  have h1 : epsilon_trichotomy x ⊓ epsilon_well_founded x ⊓ y ∈ᴮ x ⊓ z ∈ᴮ x ≤
      y =ᴮ z ⊔ y ∈ᴮ z ⊔ z ∈ᴮ y := by
    have htri : epsilon_trichotomy x ⊓ epsilon_well_founded x ⊓ y ∈ᴮ x ⊓ z ∈ᴮ x ≤
        epsilon_trichotomy x := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hy_mem : epsilon_trichotomy x ⊓ epsilon_well_founded x ⊓ y ∈ᴮ x ⊓ z ∈ᴮ x ≤
        y ∈ᴮ x := inf_le_left.trans inf_le_right
    have hz_mem : epsilon_trichotomy x ⊓ epsilon_well_founded x ⊓ y ∈ᴮ x ⊓ z ∈ᴮ x ≤
        z ∈ᴮ x := inf_le_right
    have h_iinf_y : epsilon_trichotomy x ⊓ epsilon_well_founded x ⊓ y ∈ᴮ x ⊓ z ∈ᴮ x ≤
        ⨅ z', z' ∈ᴮ x ⟹ (y =ᴮ z' ⊔ y ∈ᴮ z' ⊔ z' ∈ᴮ y) :=
      le_trans (le_inf (htri.trans (iInf_le _ y)) hy_mem) bv_imp_elim
    exact le_trans (le_inf (h_iinf_y.trans (iInf_le _ z)) hz_mem) bv_imp_elim
  exact h1

-- src/bvm_extras.lean:2420


-- src/bvm_extras.lean:2422
lemma subset_of_mem_transitive {x w : bSet 𝔹} {Γ : 𝔹} (H₁ : Γ ≤ is_transitive x)
    (H₂ : Γ ≤ w ∈ᴮ x) : Γ ≤ w ⊆ᴮ x :=
  le_trans (le_inf (le_trans H₁ (iInf_le _ w)) H₂) bv_imp_elim

-- src/bvm_extras.lean:2425


-- src/bvm_extras.lean:2428


-- src/bvm_extras.lean:2430
lemma epsilon_trichotomy_of_Ord {x a b : bSet 𝔹} {Γ : 𝔹} (Ha_mem : Γ ≤ a ∈ᴮ x)
    (Hb_mem : Γ ≤ b ∈ᴮ x) (H_Ord : Γ ≤ Ord x) :
    Γ ≤ a =ᴮ b ⊔ a ∈ᴮ b ⊔ b ∈ᴮ a := by
  have h_tri : Γ ≤ epsilon_trichotomy x :=
    le_trans (le_trans H_Ord inf_le_left) inf_le_left
  have h1 : Γ ≤ ⨅ z, z ∈ᴮ x ⟹ (a =ᴮ z ⊔ a ∈ᴮ z ⊔ z ∈ᴮ a) :=
    le_trans (le_inf (le_trans h_tri (iInf_le _ a)) Ha_mem) bv_imp_elim
  exact le_trans (le_inf (le_trans h1 (iInf_le _ b)) Hb_mem) bv_imp_elim

-- src/bvm_extras.lean:2438
lemma injects_into_of_subset {x y : bSet 𝔹} {Γ : 𝔹} (H : Γ ≤ x ⊆ᴮ y) :
    Γ ≤ injects_into x y := by
  -- Use functionMk with identity on x.func: sends x.func i to x.func i
  -- The "function" is {pair (x.func i) (x.func i) | i : x.type, x.bval i}
  -- This is functionMk (fun i => x.func i) (fun i j h => h)
  -- To show is_total x y: for x.bval i, x.func i ∈ y from H: x ⊆ y
  -- To show is_inj: from pair w₁ v₁, pair w₂ v₂ in functionMk with v₁ =ᴮ v₂:
  --   v₁ =ᴮ x.func i, v₂ =ᴮ x.func j → x.func i =ᴮ x.func j
  --   w₁ =ᴮ x.func i, w₂ =ᴮ x.func j → w₁ =ᴮ w₂
  -- Use functionMk_is_func and subset to get is_total
  -- For is_total: each x.bval i means x.func i ∈ y (from H)
  rw [subset_unfold] at H
  -- Now H : Γ ≤ ⨅ i, x.bval i ⟹ x.func i ∈ y
  -- Use functionMk (fun i => x.func i) with identity congr
  set F : x.type → bSet 𝔹 := fun i => x.func i
  have h_congr : ∀ i j, x.func i =ᴮ x.func j ≤ F i =ᴮ F j := fun i j => le_refl _
  -- functionMk F h_congr = {pair (x.func i) (x.func i) | i}
  have h_func : (⊤ : 𝔹) ≤ is_func (functionMk F h_congr) := functionMk_is_func F h_congr
  -- is_total x y functionMk: for each i with x.bval i, x.func i ∈ y
  have h_total : Γ ≤ is_total x y (functionMk F h_congr) := by
    rw [is_total_iff_is_total']; unfold is_total'
    apply le_iInf; intro i; rw [← deduction]
    -- Goal: Γ ⊓ x.bval i ≤ ⨆ j, y.bval j ⊓ pair (x.func i) (y.func j) ∈ functionMk F h_congr
    -- From H: x.func i ∈ y = ⨆ j, y.bval j ⊓ x.func i =ᴮ y.func j
    have hxi_y : Γ ⊓ x.bval i ≤ x.func i ∈ᴮ y :=
      le_trans (le_inf (le_trans inf_le_left H |>.trans (iInf_le _ i)) inf_le_right) bv_imp_elim
    rw [mem_unfold] at hxi_y
    -- hxi_y : Γ ⊓ x.bval i ≤ ⨆ j, y.bval j ⊓ x.func i =ᴮ y.func j
    calc Γ ⊓ x.bval i
        ≤ (⨆ j : y.type, y.bval j ⊓ x.func i =ᴮ y.func j) ⊓ (Γ ⊓ x.bval i) :=
          le_inf hxi_y le_rfl
      _ ≤ ⨆ j, (y.bval j ⊓ x.func i =ᴮ y.func j) ⊓ (Γ ⊓ x.bval i) :=
          (iSup_inf_eq _ _).le
      _ ≤ ⨆ j, y.bval j ⊓ pair (x.func i) (y.func j) ∈ᴮ functionMk F h_congr := by
          apply iSup_le; intro j
          apply le_iSup_of_le j
          have hyj : (y.bval j ⊓ x.func i =ᴮ y.func j) ⊓ (Γ ⊓ x.bval i) ≤ y.bval j :=
            inf_le_left.trans inf_le_left
          have hxij : (y.bval j ⊓ x.func i =ᴮ y.func j) ⊓ (Γ ⊓ x.bval i) ≤
              x.func i =ᴮ y.func j := inf_le_left.trans inf_le_right
          have hxbi : (y.bval j ⊓ x.func i =ᴮ y.func j) ⊓ (Γ ⊓ x.bval i) ≤ x.bval i :=
            inf_le_right.trans inf_le_right
          -- pair (x.func i) (x.func i) ∈ functionMk (from functionMk_self)
          -- We need pair (x.func i) (y.func j) ∈ functionMk
          -- But functionMk sends x.func i to x.func i, not y.func j
          -- We need: x.func i =ᴮ y.func j, so y.func j ≡ x.func i
          -- pair (x.func i) (x.func i) ∈ functionMk, and x.func i =ᴮ y.func j
          -- bv_rw' (H := bv_symm hxij: y.func j =ᴮ x.func i) to get pair (x.func i) (y.func j)
          refine le_inf hyj ?_
          apply bv_rw' (H := bv_symm hxij) (ϕ := fun z => pair (x.func i) z ∈ᴮ functionMk F h_congr)
            (h_congr := B_ext_pair_mem_right)
          exact le_trans hxbi (functionMk_self (h_congr := h_congr))
  -- is_inj functionMk: from the proof structure
  have h_inj : (⊤ : 𝔹) ≤ is_inj (functionMk F h_congr) := by
    -- functionMk F h_congr has type {pair (x.func i) (x.func i) | i}
    -- is_inj says: pair w₁ v₁ ∈ f, pair w₂ v₂ ∈ f, v₁ =ᴮ v₂ → w₁ =ᴮ w₂
    -- From membership extraction: w₁ =ᴮ x.func i, v₁ =ᴮ F i = x.func i
    --                            w₂ =ᴮ x.func j, v₂ =ᴮ F j = x.func j
    -- v₁ =ᴮ v₂ means x.func i =ᴮ x.func j
    -- w₁ =ᴮ x.func i =ᴮ x.func j =ᴮ w₂
    -- This is exactly functionMk_inj_of_inj with h_inj trivially false (no i ≠ j with F i =ᴮ F j → ⊥)
    -- Wait, we can't say F i =ᴮ F j → ⊥ for i ≠ j in general.
    -- Use direct is_inj proof instead:
    apply le_iInf; intro w₁; apply le_iInf; intro w₂
    apply le_iInf; intro v₁; apply le_iInf; intro v₂
    rw [← deduction, top_inf_eq]
    have hmemL : pair w₁ v₁ ∈ᴮ (functionMk F h_congr) ≤
        ⨆ i : x.type, x.bval i ⊓ pair w₁ v₁ =ᴮ pair (x.func i) (F i) := by
      simp only [mem_unfold, functionMk_type, functionMk_bval, functionMk_func]; exact le_rfl
    have hmemR : pair w₂ v₂ ∈ᴮ (functionMk F h_congr) ≤
        ⨆ j : x.type, x.bval j ⊓ pair w₂ v₂ =ᴮ pair (x.func j) (F j) := by
      simp only [mem_unfold, functionMk_type, functionMk_bval, functionMk_func]; exact le_rfl
    set ctxI := pair w₁ v₁ ∈ᴮ functionMk F h_congr ⊓ pair w₂ v₂ ∈ᴮ functionMk F h_congr ⊓ v₁ =ᴮ v₂
    calc ctxI
        ≤ (⨆ i, x.bval i ⊓ pair w₁ v₁ =ᴮ pair (x.func i) (F i)) ⊓ ctxI :=
          le_inf (inf_le_left.trans (inf_le_left.trans hmemL)) le_rfl
      _ ≤ ⨆ i, (x.bval i ⊓ pair w₁ v₁ =ᴮ pair (x.func i) (F i)) ⊓ ctxI :=
          (iSup_inf_eq _ _).le
      _ ≤ w₁ =ᴮ w₂ := by
          apply iSup_le; intro i
          calc (x.bval i ⊓ pair w₁ v₁ =ᴮ pair (x.func i) (F i)) ⊓ ctxI
              ≤ (⨆ j, x.bval j ⊓ pair w₂ v₂ =ᴮ pair (x.func j) (F j)) ⊓
                  ((x.bval i ⊓ pair w₁ v₁ =ᴮ pair (x.func i) (F i)) ⊓ ctxI) :=
                le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans hmemR))) le_rfl
            _ ≤ ⨆ j, (x.bval j ⊓ pair w₂ v₂ =ᴮ pair (x.func j) (F j)) ⊓
                  ((x.bval i ⊓ pair w₁ v₁ =ᴮ pair (x.func i) (F i)) ⊓ ctxI) :=
                (iSup_inf_eq _ _).le
            _ ≤ w₁ =ᴮ w₂ := by
                apply iSup_le; intro j
                set ctxJ := (x.bval j ⊓ pair w₂ v₂ =ᴮ pair (x.func j) (F j)) ⊓
                      ((x.bval i ⊓ pair w₁ v₁ =ᴮ pair (x.func i) (F i)) ⊓ ctxI)
                have hw1xi : ctxJ ≤ w₁ =ᴮ x.func i :=
                  inf_le_right.trans (inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_left))
                have hv1Fi : ctxJ ≤ v₁ =ᴮ F i :=
                  inf_le_right.trans (inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_right))
                have hw2xj : ctxJ ≤ w₂ =ᴮ x.func j :=
                  inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_left)
                have hv2Fj : ctxJ ≤ v₂ =ᴮ F j :=
                  inf_le_left.trans (inf_le_right.trans eq_of_eq_pair_right)
                have hv12 : ctxJ ≤ v₁ =ᴮ v₂ := inf_le_right.trans (inf_le_right.trans inf_le_right)
                -- F i = x.func i, F j = x.func j
                -- v₁ =ᴮ x.func i, v₂ =ᴮ x.func j, v₁ =ᴮ v₂ → x.func i =ᴮ x.func j
                -- w₁ =ᴮ x.func i, w₂ =ᴮ x.func j → w₁ =ᴮ w₂
                have hxi_xj : ctxJ ≤ x.func i =ᴮ x.func j :=
                  bv_trans (bv_symm hv1Fi) (bv_trans hv12 hv2Fj)
                exact bv_trans hw1xi (bv_trans hxi_xj (bv_symm hw2xj))
  -- Combine: injects_into x y via witness functionMk F h_congr
  unfold injects_into
  apply le_iSup_of_le (functionMk F h_congr)
  apply le_inf
  · exact le_inf (le_top.trans h_func) h_total
  · exact le_top.trans h_inj
-- src/bvm_extras.lean:2475
lemma injects_into_refl {Γ : 𝔹} {x : bSet 𝔹} : Γ ≤ injects_into x x :=
  injects_into_of_subset subset_self

-- src/bvm_extras.lean:2478


-- src/bvm_extras.lean:2481


-- src/bvm_extras.lean:2484


-- src/bvm_extras.lean:2486
lemma is_transitive_of_mem_Ord (y x : bSet 𝔹) : Ord x ⊓ y ∈ᴮ x ≤ is_transitive y := by
  induction y using bSet.rec' generalizing x with
  | _ y IH =>
    -- IH : ∀ a : y.type, ∀ x', Ord x' ⊓ y.func a ∈ x' ≤ is_transitive (y.func a)
    -- Goal: Ord x ⊓ y ∈ x ≤ is_transitive y = ⨅ w, w ∈ y ⟹ w ⊆ y
    apply le_iInf; intro w; rw [← deduction]
    -- Goal: Ord x ⊓ y ∈ x ⊓ w ∈ y ≤ w ⊆ y = ⨅ z, z ∈ w ⟹ z ∈ y
    rw [subset_unfold']; apply le_iInf; intro z; rw [← deduction]
    -- Goal: Ord x ⊓ y ∈ x ⊓ w ∈ y ⊓ z ∈ w ≤ z ∈ y
    set ctx := Ord x ⊓ y ∈ᴮ x ⊓ w ∈ᴮ y ⊓ z ∈ᴮ w
    -- Extract relevant information
    have hOrd : ctx ≤ Ord x := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hyx : ctx ≤ y ∈ᴮ x := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hwy : ctx ≤ w ∈ᴮ y := inf_le_left.trans inf_le_right
    have hzw : ctx ≤ z ∈ᴮ w := inf_le_right
    -- is_transitive x: y ⊆ x
    have hy_sub_x : ctx ≤ y ⊆ᴮ x :=
      subset_of_mem_transitive (hOrd.trans inf_le_right) hyx
    -- w ∈ x
    have hwx : ctx ≤ w ∈ᴮ x :=
      mem_of_mem_subset hy_sub_x hwy
    -- is_transitive x: w ⊆ x
    have hw_sub_x : ctx ≤ w ⊆ᴮ x :=
      subset_of_mem_transitive (hOrd.trans inf_le_right) hwx
    -- z ∈ x
    have hzx : ctx ≤ z ∈ᴮ x :=
      mem_of_mem_subset hw_sub_x hzw
    -- Apply epsilon_dichotomy x y z with ewo x from Ord x
    have h_tri : ctx ≤ y =ᴮ z ⊔ y ∈ᴮ z ⊔ z ∈ᴮ y := by
      have hewo : ctx ≤ epsilon_well_orders x := hOrd.trans inf_le_left
      have h_step1 : ctx ≤ z ∈ᴮ x ⟹ (y =ᴮ z ⊔ y ∈ᴮ z ⊔ z ∈ᴮ y) :=
        le_trans (le_inf (hewo.trans (epsilon_dichotomy x y z)) hyx) bv_imp_elim
      exact le_trans (le_inf h_step1 hzx) bv_imp_elim
    -- Case analysis on the trichotomy using bv_or_elim_right
    -- h_tri : ctx ≤ y =ᴮ z ⊔ y ∈ z ⊔ z ∈ y
    calc ctx
        ≤ (y =ᴮ z ⊔ y ∈ᴮ z ⊔ z ∈ᴮ y) ⊓ ctx := le_inf h_tri le_rfl
      _ ≤ z ∈ᴮ y := by
          apply bv_or_elim_left
          · -- (y =ᴮ z ⊔ y ∈ z) ⊓ ctx ≤ z ∈ y
            apply bv_or_elim_left
            · -- (y =ᴮ z) ⊓ ctx ≤ z ∈ y: get bot
              -- z ∈ w and y =ᴮ z → y ∈ w (rewrite); w ∈ y and y ∈ w → bot
              apply le_trans _ bot_le
              -- Goal: (y =ᴮ z) ⊓ ctx ≤ ⊥
              have h_yw : (y =ᴮ z) ⊓ ctx ≤ y ∈ᴮ w :=
                bv_rw' (H := inf_le_left) (ϕ := fun v => v ∈ᴮ w) (h_congr := B_ext_mem_left)
                  (H_new := le_trans inf_le_right hzw)
              exact bot_of_mem_mem' y w h_yw (inf_le_right.trans hwy)
            · -- (y ∈ z) ⊓ ctx ≤ z ∈ y: get bot
              -- y ∈ z, z ∈ w, w ∈ y → derive bot using induction
              apply le_trans _ bot_le
              -- From w ∈ y: get index i_w
              have hwmem_iSup : (y ∈ᴮ z) ⊓ ctx ≤ ⨆ i : y.type, y.bval i ⊓ w =ᴮ y.func i := by
                calc (y ∈ᴮ z) ⊓ ctx ≤ w ∈ᴮ y := inf_le_right.trans hwy
                  _ = ⨆ i : y.type, y.bval i ⊓ w =ᴮ y.func i := mem_unfold
              calc (y ∈ᴮ z) ⊓ ctx
                  ≤ (⨆ i : y.type, y.bval i ⊓ w =ᴮ y.func i) ⊓ ((y ∈ᴮ z) ⊓ ctx) :=
                    le_inf hwmem_iSup le_rfl
                _ ≤ ⨆ i, (y.bval i ⊓ w =ᴮ y.func i) ⊓ ((y ∈ᴮ z) ⊓ ctx) :=
                    (iSup_inf_eq _ _).le
                _ ≤ ⊥ := by
                    apply iSup_le; intro i_w
                    set ctx2 := (y.bval i_w ⊓ w =ᴮ y.func i_w) ⊓ ((y ∈ᴮ z) ⊓ ctx)
                    have hw_eq : ctx2 ≤ w =ᴮ y.func i_w := inf_le_left.trans inf_le_right
                    have h_hyz : ctx2 ≤ y ∈ᴮ z := inf_le_right.trans inf_le_left
                    -- y.func i_w ∈ x from w ∈ x rewritten
                    have hyf_x : ctx2 ≤ y.func i_w ∈ᴮ x :=
                      bv_rw' (H := bv_symm hw_eq) (ϕ := fun v => v ∈ᴮ x) (h_congr := B_ext_mem_left)
                        (H_new := le_trans inf_le_right (inf_le_right.trans hwx))
                    -- Apply IH i_w x
                    have h_ihiw : ctx2 ≤ is_transitive (y.func i_w) :=
                      le_trans (le_inf (le_trans inf_le_right (inf_le_right.trans hOrd)) hyf_x) (IH i_w x)
                    -- is_transitive (y.func i_w): z ∈ y.func i_w → z ⊆ y.func i_w
                    have h_z_in_yfi : ctx2 ≤ z ∈ᴮ y.func i_w :=
                      bv_rw' (H := bv_symm hw_eq) (ϕ := fun v => z ∈ᴮ v) (h_congr := B_ext_mem_right)
                        (H_new := le_trans inf_le_right (inf_le_right.trans hzw))
                    have h_ztrans : ctx2 ≤ z ⊆ᴮ y.func i_w :=
                      subset_of_mem_transitive h_ihiw h_z_in_yfi
                    -- y ∈ z and z ⊆ y.func i_w → y ∈ y.func i_w = y ∈ w
                    have h_y_yfi : ctx2 ≤ y ∈ᴮ y.func i_w :=
                      mem_of_mem_subset h_ztrans h_hyz
                    have h_yw : ctx2 ≤ y ∈ᴮ w :=
                      bv_rw' (H := hw_eq) (ϕ := fun v => y ∈ᴮ v) (h_congr := B_ext_mem_right)
                        (H_new := h_y_yfi)
                    -- y ∈ w ∧ w ∈ y → bot
                    exact bot_of_mem_mem' y w h_yw (le_trans inf_le_right (inf_le_right.trans hwy))
          · -- (z ∈ y) ⊓ ctx ≤ z ∈ y
            exact inf_le_left

-- src/bvm_extras.lean:2520
lemma is_ewo_of_mem_Ord (y x : bSet 𝔹) : Ord x ⊓ y ∈ᴮ x ≤ epsilon_well_orders y := by
  -- epsilon_well_orders y = epsilon_trichotomy y ⊓ epsilon_well_founded y
  apply le_inf
  · -- epsilon_trichotomy y = ⨅ w, w ∈ y ⟹ ⨅ z, z ∈ y ⟹ (w =ᴮ z ⊔ w ∈ z ⊔ z ∈ y)
    apply le_iInf; intro w; rw [← deduction]
    apply le_iInf; intro z; rw [← deduction]
    -- Goal: Ord x ⊓ y ∈ x ⊓ w ∈ y ⊓ z ∈ y ≤ w =ᴮ z ⊔ w ∈ z ⊔ z ∈ y
    set ctx := Ord x ⊓ y ∈ᴮ x ⊓ w ∈ᴮ y ⊓ z ∈ᴮ y
    have hOrd : ctx ≤ Ord x := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hyx : ctx ≤ y ∈ᴮ x := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hwy : ctx ≤ w ∈ᴮ y := inf_le_left.trans inf_le_right
    have hzy : ctx ≤ z ∈ᴮ y := inf_le_right
    -- y ⊆ x (from Ord x ⊃ is_transitive x and y ∈ x)
    have hy_sub_x : ctx ≤ y ⊆ᴮ x :=
      subset_of_mem_transitive (hOrd.trans inf_le_right) hyx
    -- w ∈ x, z ∈ x
    have hwx : ctx ≤ w ∈ᴮ x := mem_of_mem_subset hy_sub_x hwy
    have hzx : ctx ≤ z ∈ᴮ x := mem_of_mem_subset hy_sub_x hzy
    -- epsilon_trichotomy x applied to w, z in x
    have hewo : ctx ≤ epsilon_well_orders x := hOrd.trans inf_le_left
    have htri : ctx ≤ epsilon_trichotomy x := hewo.trans inf_le_left
    have h_step0 : ctx ≤ ⨅ z', z' ∈ᴮ x ⟹ (w =ᴮ z' ⊔ w ∈ᴮ z' ⊔ z' ∈ᴮ w) :=
      le_trans (le_inf (htri.trans (iInf_le _ w)) hwx) bv_imp_elim
    exact le_trans (le_inf (h_step0.trans (iInf_le _ z)) hzx) bv_imp_elim
  · -- epsilon_well_founded y = ⨅ u, u ⊆ y ⟹ (uᶜ =ᴮ ∅ ⟹ ⨆ v, v ∈ u ⊓ ⨅ z', z' ∈ u ⟹ (z' ∈ v)ᶜ)
    -- Use epsilon_well_founded x applied to u: need u ⊆ x
    -- u ⊆ y ⊆ x → u ⊆ x
    apply le_iInf; intro u
    rw [← deduction, ← deduction]
    -- Goal: Ord x ⊓ y ∈ x ⊓ u ⊆ y ⊓ (u =ᴮ ∅)ᶜ ≤ ⨆ v, v ∈ u ⊓ ⨅ z', z' ∈ u ⟹ (z' ∈ v)ᶜ
    set ctx2 := Ord x ⊓ y ∈ᴮ x ⊓ u ⊆ᴮ y ⊓ (u =ᴮ ∅)ᶜ
    have hOrd2 : ctx2 ≤ Ord x := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hyx2 : ctx2 ≤ y ∈ᴮ x := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have huby : ctx2 ≤ u ⊆ᴮ y := inf_le_left.trans inf_le_right
    have hne : ctx2 ≤ (u =ᴮ ∅)ᶜ := inf_le_right
    -- y ⊆ x
    have hy_sub_x2 : ctx2 ≤ y ⊆ᴮ x :=
      subset_of_mem_transitive (hOrd2.trans inf_le_right) hyx2
    -- u ⊆ y ⊆ x → u ⊆ x
    have hubx : ctx2 ≤ u ⊆ᴮ x := subset_trans' huby hy_sub_x2
    -- epsilon_well_founded x: u ⊆ x ∧ u ≠ ∅ → ⨆ v, v ∈ u ⊓ ⨅ z', z' ∈ u ⟹ (z' ∈ v)ᶜ
    have hewo2 : ctx2 ≤ epsilon_well_orders x := hOrd2.trans inf_le_left
    have hwf2 : ctx2 ≤ epsilon_well_founded x := hewo2.trans inf_le_right
    have hwf3 : ctx2 ≤ u ⊆ᴮ x ⟹ ((u =ᴮ ∅)ᶜ ⟹ ⨆ v, v ∈ᴮ u ⊓ (⨅ z', z' ∈ᴮ u ⟹ (z' ∈ᴮ v)ᶜ)) :=
      hwf2.trans (iInf_le _ u)
    have hwf4 : ctx2 ≤ (u =ᴮ ∅)ᶜ ⟹ ⨆ v, v ∈ᴮ u ⊓ (⨅ z', z' ∈ᴮ u ⟹ (z' ∈ᴮ v)ᶜ) :=
      le_trans (le_inf hwf3 hubx) bv_imp_elim
    exact le_trans (le_inf hwf4 hne) bv_imp_elim

-- src/bvm_extras.lean:2551
theorem Ord_of_mem_Ord {x y : bSet 𝔹} {Γ : 𝔹} (H_mem : Γ ≤ x ∈ᴮ y) (H_Ord : Γ ≤ Ord y) :
    Γ ≤ Ord x :=
  le_inf
    (le_trans (le_inf H_Ord H_mem) (is_ewo_of_mem_Ord x y))
    (le_trans (le_inf H_Ord H_mem) (is_transitive_of_mem_Ord x y))

-- src/bvm_extras.lean:2638


-- src/bvm_extras.lean:2647


-- src/bvm_extras.lean:2665


-- src/bvm_extras.lean:2671


-- src/bvm_extras.lean:2674


-- src/bvm_extras.lean:2677


-- src/bvm_extras.lean:2680
def closed_under_successor (Γ : 𝔹) (x : bSet 𝔹) := Γ ≤ ⨅ y, y ∈ᴮ x ⟹ succ y ∈ᴮ x

-- src/bvm_extras.lean:2682
def omega_spec (ω : bSet 𝔹) : Prop :=
  (∀ {Γ : 𝔹}, Γ ≤ not_empty ω ∧ closed_under_successor Γ ω) ∧
  ∀ (x : bSet 𝔹) {Γ : 𝔹} (H₁ : Γ ≤ ∅ ∈ᴮ x) (H₂ : closed_under_successor Γ x), Γ ≤ ω ⊆ᴮ x

-- src/bvm_extras.lean:2684
lemma omega_closed_under_succ {Γ : 𝔹} : closed_under_successor Γ (bSet.omega) := by
  unfold closed_under_successor
  -- Goal: Γ ≤ ⨅ y, y ∈ omega ⟹ succ y ∈ omega
  apply le_iInf; intro y; rw [← deduction]
  -- Goal: Γ ⊓ y ∈ omega ≤ succ y ∈ omega
  -- Extract index k from y ∈ omega
  have h_ymem : Γ ⊓ y ∈ᴮ (bSet.omega : bSet 𝔹) ≤
      ⨆ k : ULift ℕ, y =ᴮ bSet.of_nat k.down := by
    apply inf_le_right.trans
    -- y ∈ omega = ⨆ k, omega.bval k ⊓ y =ᴮ omega.func k
    rw [mem_unfold]
    -- omega.bval k = ⊤ (by check_bval_top), omega.func k = of_nat k.down (by omega_func)
    apply iSup_le; intro k; apply le_iSup_of_le k
    simp only [check_bval_top, top_inf_eq]; exact le_of_eq (congrArg (y =ᴮ ·) omega_func)
  -- Carry context and use iSup
  calc Γ ⊓ y ∈ᴮ (bSet.omega : bSet 𝔹)
      ≤ (⨆ k : ULift ℕ, y =ᴮ bSet.of_nat k.down) ⊓ (Γ ⊓ y ∈ᴮ (bSet.omega : bSet 𝔹)) :=
        le_inf h_ymem le_rfl
    _ ≤ ⨆ k : ULift ℕ, (y =ᴮ bSet.of_nat k.down) ⊓ (Γ ⊓ y ∈ᴮ (bSet.omega : bSet 𝔹)) :=
        (iSup_inf_eq _ _).le
    _ ≤ succ y ∈ᴮ (bSet.omega : bSet 𝔹) := by
        apply iSup_le; intro k
        -- Context: (y =ᴮ of_nat k.down) ⊓ ctx
        -- succ y =ᴮ succ (of_nat k.down) = of_nat (k.down + 1)
        have h_yk : (y =ᴮ bSet.of_nat k.down) ⊓ (Γ ⊓ y ∈ᴮ (bSet.omega : bSet 𝔹)) ≤
            y =ᴮ bSet.of_nat k.down := inf_le_left
        -- succ (of_nat k.down) = of_nat (k.down + 1)
        have h_succ_eq : succ (bSet.of_nat k.down : bSet 𝔹) = bSet.of_nat (k.down + 1) :=
          (@check_succ_eq_succ_check k.down 𝔹 _).symm
        -- succ y ∈ omega from y =ᴮ of_nat k.down and of_nat (k.down+1) ∈ omega
        have h_mem : (y =ᴮ bSet.of_nat k.down) ⊓ (Γ ⊓ y ∈ᴮ (bSet.omega : bSet 𝔹)) ≤
            bSet.of_nat (k.down + 1) ∈ᴮ (bSet.omega : bSet 𝔹) :=
          le_top.trans of_nat_mem_omega
        -- succ y ∈ omega via: succ y =ᴮ succ (of_nat k) (from y =ᴮ of_nat k via B_ext_succ)
        --                    and succ (of_nat k) = of_nat (k+1) ∈ omega
        rw [← h_succ_eq] at h_mem
        -- h_mem : ... ≤ succ (of_nat k) ∈ omega
        -- succ y ∈ omega from y =ᴮ of_nat k
        apply bv_rw' (H := h_yk) (ϕ := fun z => succ z ∈ᴮ (bSet.omega : bSet 𝔹))
        · -- B_ext (fun z => succ z ∈ omega)
          exact B_ext_term (ϕ := fun v => v ∈ᴮ (bSet.omega : bSet 𝔹)) (t := succ)
            B_ext_mem_left B_congr_succ
        · exact h_mem

-- src/bvm_extras.lean:2694
lemma omega_nonempty {Γ : 𝔹} : Γ ≤ not_empty bSet.omega := by
  unfold not_empty
  rw [nonempty_iff_exists_mem]
  exact le_iSup_of_le (of_nat 0) of_nat_mem_omega

-- src/bvm_extras.lean:2701
lemma omega_is_omega : omega_spec (bSet.omega : bSet 𝔹) := by
  constructor
  · intro Γ; exact ⟨omega_nonempty, omega_closed_under_succ⟩
  · intro x Γ H₁ H₂
    -- Need: Γ ≤ omega ⊆ x
    -- omega = bSet.mk (ULift ℕ) (fun k => of_nat k.down) (fun _ => ⊤)
    -- omega ⊆ x = ⨅ k : ULift ℕ, ⊤ ⟹ of_nat k.down ∈ x = ⨅ k, of_nat k.down ∈ x
    rw [subset_unfold]
    apply le_iInf; intro k
    -- Need: Γ ≤ omega.bval k ⟹ omega.func k ∈ x = ⊤ ⟹ of_nat k.down ∈ x
    simp only [omega_func, check_bval_top, top_imp]
    -- Need: Γ ≤ of_nat k.down ∈ x, prove by induction on k.down
    suffices h : ∀ n : ℕ, Γ ≤ of_nat n ∈ᴮ x from h k.down
    intro n
    induction n with
    | zero =>
        -- of_nat 0 = 0 ∈ x: use H₁ : Γ ≤ ∅ ∈ x and 0 =ᴮ ∅
        exact bv_rw' (H := @zero_eq_empty 𝔹 _ Γ) (H_new := H₁) (h_congr := B_ext_mem_left)
    | succ n ih =>
        -- of_nat (n+1) = succ (of_nat n) ∈ x from H₂ applied to ih
        rw [@check_succ_eq_succ_check n 𝔹 _]
        -- Goal: Γ ≤ succ (of_nat n) ∈ x
        -- From H₂ = closed_under_successor Γ x = Γ ≤ ⨅ y, y ∈ x ⟹ succ y ∈ x
        -- Specialize at of_nat n: Γ ≤ (of_nat n ∈ x ⟹ succ (of_nat n) ∈ x)
        exact le_trans (le_inf (le_trans H₂ (iInf_le _ (of_nat n))) ih) bv_imp_elim

-- src/bvm_extras.lean:2714
lemma Ord_omega {Γ : 𝔹} : Γ ≤ Ord (omega : bSet 𝔹) :=
  le_inf (check_ewo PSet.is_ewo_omega) (check_is_transitive PSet.is_transitive_omega)

-- src/bvm_extras.lean:2717
lemma Ord_of_nat {Γ : 𝔹} {n : ℕ} : Γ ≤ Ord (of_nat n) :=
  Ord_of_mem_Ord of_nat_mem_omega Ord_omega

-- src/bvm_extras.lean:2719
lemma Ord_one {Γ : 𝔹} : Γ ≤ Ord (1 : bSet 𝔹) := Ord_of_nat

-- src/bvm_extras.lean:2721
lemma Ord_zero {Γ : 𝔹} : Γ ≤ Ord (0 : bSet 𝔹) := Ord_of_nat

-- src/bvm_extras.lean:2723
lemma of_nat_subset_omega {n : ℕ} {Γ : 𝔹} : Γ ≤ of_nat n ⊆ᴮ omega :=
  subset_of_mem_transitive (le_trans Ord_omega inf_le_right) of_nat_mem_omega

-- src/bvm_extras.lean:2727
/-- ℵ₁ is defined as: the least ordinal which does not inject into ω -/
@[reducible] def aleph_one_Ord_spec (x : bSet 𝔹) : 𝔹 :=
  (injects_into x omega)ᶜ ⊓
    (Ord x ⊓ (⨅ y, Ord y ⟹ ((injects_into y bSet.omega)ᶜ ⟹ x ⊆ᴮ y)))

-- src/bvm_extras.lean:2730


-- src/bvm_extras.lean:2736


-- src/bvm_extras.lean:2741


-- src/bvm_extras.lean:2743


end ordinals

-- ============================================================
-- src/bvm_extras.lean:2749-2793: section zorns_lemma
-- ============================================================

section zorns_lemma
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]

-- src/bvm_extras.lean:2753
theorem bSet_zorns_lemma' {Γ : 𝔹} :
    Γ ≤ ⨅ (X : bSet 𝔹), (X =ᴮ ∅)ᶜ ⟹
      ((⨅ y, (y ⊆ᴮ X ⊓ (⨅ (w₁ : bSet 𝔹), ⨅ (w₂ : bSet 𝔹),
          w₁ ∈ᴮ y ⊓ w₂ ∈ᴮ y ⟹ (w₁ ⊆ᴮ w₂ ⊔ w₂ ⊆ᴮ w₁))) ⟹ bv_union y ∈ᴮ X) ⟹
        (⨆ c, c ∈ᴮ X ⊓ (⨅ z, z ∈ᴮ X ⟹ (c ⊆ᴮ z ⟹ c =ᴮ z)))) := by
  apply le_iInf; intro X
  rw [← curry_uncurry]
  suffices h : (⨅ (Y : bSet 𝔹), ((Y =ᴮ ∅)ᶜ ⊓ ⨅ y, (y ⊆ᴮ Y ⊓
      (⨅ (w₁ : bSet 𝔹), ⨅ (w₂ : bSet 𝔹),
        w₁ ∈ᴮ y ⊓ w₂ ∈ᴮ y ⟹ (w₁ ⊆ᴮ w₂ ⊔ w₂ ⊆ᴮ w₁))) ⟹ bv_union y ∈ᴮ Y) ⟹
    (⨆ c, c ∈ᴮ Y ⊓ (⨅ z, z ∈ᴮ Y ⟹ (c ⊆ᴮ z ⟹ c =ᴮ z)))) = ⊤ by
    exact le_top.trans (h ▸ iInf_le _ X)
  apply core_aux_lemma2
  · exact B_ext_inf (h₁ := B_ext_neg (h := B_ext_bv_eq_left))
      (h₂ := B_ext_iInf (h := fun y => B_ext_imp
        (h₁ := B_ext_inf B_ext_subset_right B_ext_const)
        (h₂ := B_ext_mem_right)))
  · exact B_ext_iSup (h := fun c => B_ext_inf (h₁ := B_ext_mem_right)
      (h₂ := B_ext_iInf (h := fun z => B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const))))
  · intro u hu
    have h_nonempty : (u =ᴮ ∅)ᶜ = ⊤ := top_unique (hu ▸ inf_le_left)
    have h_chain : (⊤ : 𝔹) ≤ ⨅ y, (y ⊆ᴮ u ⊓
        (⨅ (w₁ : bSet 𝔹), ⨅ (w₂ : bSet 𝔹),
          w₁ ∈ᴮ y ⊓ w₂ ∈ᴮ y ⟹ (w₁ ⊆ᴮ w₂ ⊔ w₂ ⊆ᴮ w₁))) ⟹ bv_union y ∈ᴮ u :=
      hu ▸ inf_le_right
    exact top_unique (bSet_zorns_lemma u h_nonempty h_chain)
  · apply top_unique; apply le_iSup_of_le ({∅} : bSet 𝔹)
    apply le_inf
    · apply nonempty_of_exists_mem; apply le_iSup_of_le (∅ : bSet 𝔹)
      have hmem : (∅ : bSet 𝔹) ∈ᴮ ({∅} : bSet 𝔹) = ⊤ := by
        simp [mem_singleton_bSet, bv_eq_refl]
      exact le_of_eq hmem.symm
    · apply le_iInf; intro y; apply bv_imp_intro_lemma; rw [top_inf_eq]
      simp only [mem_singleton_bSet]
      apply le_sup_of_le_left
      rw [eq_iff_subset_subset]
      apply le_inf
      · -- Goal: ctx ≤ bv_union y ⊆ᴮ ∅
        -- Rewrite via the propositional equality from subset_unfold'
        rw [show bv_union y ⊆ᴮ (∅ : bSet 𝔹) = ⨅ w : bSet 𝔹, w ∈ᴮ bv_union y ⟹ w ∈ᴮ ∅
              from subset_unfold']
        apply le_iInf; intro w; apply bv_imp_intro_lemma
        -- goal: ctx ⊓ w ∈ bv_union y ≤ w ∈ ∅, w : bSet 𝔹
        -- Step 1: from bv_union_spec_split, w ∈ bv_union y ↔ ⨆ z, z ∈ y ⊓ w ∈ z
        -- Then use y ⊆ {∅} to show z = ∅, then w ∈ z = w ∈ ∅ = ⊥
        apply le_trans (b := y ⊆ᴮ ({∅} : bSet 𝔹) ⊓ ⨆ z, z ∈ᴮ y ⊓ w ∈ᴮ z)
        · exact le_inf (inf_le_left.trans inf_le_left) ((bv_union_spec_split y w).mp inf_le_right)
        · rw [inf_iSup_eq']; apply iSup_le; intro z
          -- goal: y ⊆ {∅} ⊓ (z ∈ y ⊓ w ∈ z) ≤ w ∈ ∅
          -- First: z ∈ y ⊓ y ⊆ {∅} ≤ z ∈ {∅} = z =ᴮ ∅ ⊔ z ∈ ∅
          have hz_sing : y ⊆ᴮ ({∅} : bSet 𝔹) ⊓ (z ∈ᴮ y ⊓ w ∈ᴮ z) ≤ z ∈ᴮ ({∅} : bSet 𝔹) :=
            mem_of_mem_subset inf_le_left (inf_le_right.trans inf_le_left)
          -- Second: z ∈ {∅} simplifies to z =ᴮ ∅ ⊔ z ∈ ∅
          have hz_eq : y ⊆ᴮ ({∅} : bSet 𝔹) ⊓ (z ∈ᴮ y ⊓ w ∈ᴮ z) ≤ z =ᴮ (∅ : bSet 𝔹) := by
            have hh := hz_sing; simp only [mem_singleton_bSet] at hh
            have hbot_z : z ∈ᴮ (∅ : bSet 𝔹) = ⊥ := by
              rw [mem_unfold]; exact exists_over_empty _
            simpa only [hbot_z, sup_bot_eq] using hh
          -- Third: use bv_rw' to substitute z =ᴮ ∅ into w ∈ z giving w ∈ ∅
          exact bv_rw' (H := bv_symm hz_eq)
            (h_congr := B_ext_mem_right) (H_new := inf_le_right.trans inf_le_right)
      · exact le_trans le_top empty_subset

end zorns_lemma

-- ============================================================
-- src/bvm_extras.lean:2795-2821: section CH
-- ============================================================

section CH
variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹]

-- src/bvm_extras.lean:2803


-- src/bvm_extras.lean:2805


-- src/bvm_extras.lean:2807
lemma CH_iff_CH₂ : ∀ {Γ : 𝔹}, Γ ≤ CH ↔ Γ ≤ CH₂ := by
  intro Γ
  constructor
  · intro H
    -- H : Γ ≤ CH = (D_CH)ᶜ; want Γ ≤ CH₂ = (D_CH₂)ᶜ
    -- Since D_CH₂ ≤ D_CH, we have (D_CH)ᶜ ≤ (D_CH₂)ᶜ
    apply H.trans
    apply compl_le_compl
    -- D_CH₂ = ⨆ x, Ord x ⊓ (ω≺x)ᶜ ⊓ (x≺𝒫ω)ᶜ
    -- D_CH = ⨆ x, Ord x ⊓ ⨆ y, (ω≺x)ᶜ ⊓ (x≺y)ᶜ ⊓ y≼𝒫ω
    apply iSup_le; intro x
    apply le_iSup_of_le x
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    -- ⨆ y, (ω≺x)ᶜ ⊓ (x≺y)ᶜ ⊓ y≼𝒫ω: witness y = 𝒫ω
    apply le_iSup_of_le (bv_powerset omega)
    -- (ω≺x)ᶜ ⊓ (x≺𝒫ω)ᶜ ⊓ (𝒫ω ≼ 𝒫ω)
    -- LHS = (Ord x ⊓ (ω≺x)ᶜ) ⊓ (x≺𝒫ω)ᶜ
    refine le_inf (le_inf ?_ ?_) injects_into_refl
    · exact inf_le_left.trans inf_le_right  -- (ω≺x)ᶜ from (Ord x ⊓ (ω≺x)ᶜ) ⊓ (x≺𝒫ω)ᶜ
    · exact inf_le_right                    -- (x≺𝒫ω)ᶜ
  · intro H
    -- H : Γ ≤ CH₂ = (D_CH₂)ᶜ; want Γ ≤ CH = (D_CH)ᶜ
    -- Since D_CH ≤ D_CH₂, we have (D_CH₂)ᶜ ≤ (D_CH)ᶜ
    apply H.trans
    apply compl_le_compl
    -- Goal: D_CH ≤ D_CH₂
    apply iSup_le; intro x
    apply le_iSup_of_le x
    -- Goal: Ord x ⊓ ⨆ y, (ω≺x)ᶜ ⊓ (x≺y)ᶜ ⊓ y≼𝒫ω ≤ Ord x ⊓ (ω≺x)ᶜ ⊓ (x≺𝒫ω)ᶜ
    -- Target is ((Ord x ⊓ (ω≺x)ᶜ) ⊓ (x≺𝒫ω)ᶜ)
    refine le_inf (le_inf inf_le_left ?_) ?_
    · -- (ω≺x)ᶜ from ⨆ y, (ω≺x)ᶜ ⊓ (x≺y)ᶜ ⊓ y≼𝒫ω
      -- distribute iSup into the meet, then each branch has (ω≺x)ᶜ
      rw [inf_iSup_eq']; apply iSup_le; intro y
      -- goal: Ord x ⊓ ((ω≺x)ᶜ ⊓ (x≺y)ᶜ ⊓ y≼𝒫ω) ≤ (ω≺x)ᶜ
      exact inf_le_right.trans (inf_le_left.trans inf_le_left)
    · -- (x≺𝒫ω)ᶜ from ⨆ y, (ω≺x)ᶜ ⊓ (x≺y)ᶜ ⊓ y≼𝒫ω via bSet_lt_of_lt_of_le
      rw [inf_iSup_eq']; apply iSup_le; intro y
      -- goal: Ord x ⊓ ((ω≺x)ᶜ ⊓ (x≺y)ᶜ ⊓ y≼𝒫ω) ≤ (x≺𝒫ω)ᶜ
      exact bSet_lt_of_lt_of_le (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (inf_le_right.trans inf_le_right)

end CH

end bSet
end Mod_Flypitch4_BvmExtras


