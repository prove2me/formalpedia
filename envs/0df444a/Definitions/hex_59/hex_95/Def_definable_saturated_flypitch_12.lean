-- Prove2me | Definitions.hex_59.hex_95.Def_definable_saturated_flypitch_12
-- name    : definable_saturated_flypitch_12
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:55:42.864894+00:00
-- url     : https://prove2.me/theorems/5995e36a-5128-5a58-aa62-5aed1e49f14c
-- title:
--   Definable saturated arithmetic: Flypitch4 Boolean-valued forcing supplement (12)
-- statement:
--   Supplementary Boolean-valued set theory and forcing lemmas from `Flypitch4` (not already present in `Def_CH_Cohen_Library01`–`10`) required for the relative consistency of CH with a parameter-free definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   This bundle extends `Def_CH_Cohen_Library10` with declarations from: Flypitch4.Zfc, Flypitch4.ForcingRandom.
--
--   **Formalization Note.** Ported under Apache-2.0 from Jesse Han and Floris van Doorn's Flypitch, Ian Klatzco's Lean 4 port, and Elliot Glazer's `erdos501` (`218d1c1e46f77d4db80e566d1721782e85b94a17`).
-- source:
--   https://github.com/elliotglazer/erdos501/tree/218d1c1e46f77d4db80e566d1721782e85b94a17/Flypitch4

import Definitions.hex_57.hex_c8.Def_CH_Cohen_Library10
import Definitions.hex_b7.hex_5a.Def_definable_saturated_flypitch_11
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn
import Mathlib.Probability.ProductMeasure
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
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
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Flypitch4_Zfc
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/zfc.lean (552 lines) — Task 22 -/


open Fol bSet

universe u

-- ============================================================
-- The language of ZFC (src/zfc.lean:32-46)
-- ============================================================

-- ============================================================
-- The Boolean-valued V model (src/zfc.lean:48-113)
-- ============================================================

variable {β : Type 0} [NontrivialCompleteBooleanAlgebra β]

variable (β)

variable {β}

-- ============================================================
-- Bounded terms/formulas for L_ZFC (src/zfc.lean:115-140)
-- ============================================================

-- ============================================================
-- Simp lemmas for boolean_realize (src/zfc.lean:142-176)
-- ============================================================

-- ============================================================
-- Ordinal predicates (src/zfc.lean:307-327)
-- ============================================================

-- ============================================================
-- The ZFC axioms as sentences (src/zfc.lean:179-382)
-- ============================================================

-- axiom of emptyset: ∀ x, x ∉ ∅


lemma bSet_models_emptyset : ⊤ ⊩[V β] axiom_of_emptyset := by
  change ⊤ ≤ _
  simp only [axiom_of_emptyset, boolean_realize_sentence_all,
             boolean_realize_bounded_formula_not, boolean_realize_bounded_formula,
             V_eq, boolean_realize_bounded_term_emptyset']
  exact le_iInf (fun x => empty_spec)

-- axiom of ordered pairs: ∀ x y z w, pair(x,y) = pair(z,w) ↔ x=z ∧ y=w


lemma bSet_models_ordered_pairs : ⊤ ⊩[V β] axiom_of_ordered_pairs := by
  change ⊤ ≤ _
  simp only [axiom_of_ordered_pairs, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_and,
             boolean_realize_bounded_term_pair', boolean_realize_bounded_term, DVec.nth, V_eq, V_forall]
  apply le_iInf; intro a; apply le_iInf; intro b; apply le_iInf; intro x; apply le_iInf; intro y
  -- goal: ⊤ ≤ bihimp (pair a b =ᴮ pair x y) (a =ᴮ x ⊓ b =ᴮ y)
  have heq : pair a b =ᴮ pair x y = a =ᴮ x ⊓ b =ᴮ y :=
    le_antisymm (le_inf eq_of_eq_pair_left eq_of_eq_pair_right)
                (pair_congr inf_le_left inf_le_right)
  show ⊤ ≤ bihimp (pair a b =ᴮ pair x y) (a =ᴮ x ⊓ b =ᴮ y)
  rw [heq]
  -- Need: ⊤ ≤ bihimp (a =ᴮ x ⊓ b =ᴮ y) (a =ᴮ x ⊓ b =ᴮ y)
  rw [bihimp_self]

-- axiom of extensionality: ∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y


lemma bSet_models_extensionality : ⊤ ⊩[V β] axiom_of_extensionality := by
  change ⊤ ≤ _
  simp only [axiom_of_extensionality, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_term, DVec.nth, V_forall, V_eq]
  apply le_iInf; intro x; apply le_iInf; intro y
  -- goal: ⊤ ≤ (⨅ z, bihimp (z ∈ x) (z ∈ y)) ⟹ (x =ᴮ y)
  rw [← _root_.deduction]
  -- goal: ⊤ ⊓ (⨅ z, bihimp (z ∈ x) (z ∈ y)) ≤ x =ᴮ y
  rw [top_inf_eq]
  -- goal: ⨅ z, bihimp (z ∈ x) (z ∈ y) ≤ x =ᴮ y
  apply le_trans ?_ (bSet_axiom_of_extensionality x y)
  apply le_iInf; intro z
  apply le_trans (iInf_le _ z)
  -- bihimp A B = (B ⇨ A) ⊓ (A ⇨ B); imp A B = Aᶜ ⊔ B; himp_eq: A ⇨ B = B ⊔ Aᶜ
  apply le_inf
  · exact le_trans inf_le_right (by simp [himp_eq, imp, sup_comm])
  · exact le_trans inf_le_left (by simp [himp_eq, imp, sup_comm])

-- axiom schema of strong collection (src/zfc.lean:208-211)


lemma lift2_helper {n l} (f : bounded_preformula L_ZFC n l) {k} (m : ℕ) :
    (f ↑ᶠᵇ' (k + 2) # m).fst = ((f ↑ᶠᵇ' (k + 1) # m) ↑ᶠᵇ' 1 # m).fst := by
  simp only [lift_bounded_formula_fst]
  rw [lift_formula_at2_medium] <;> omega

lemma B_ext_left_realize_bounded_formula {n : ℕ} (ϕ : bounded_formula L_ZFC (n + 1))
    (xs : DVec (V β) n) (x y : V β) :
    x =ᴮ y ⊓ boolean_realize_bounded_formula (DVec.cons x xs) ϕ DVec.nil ≤
    boolean_realize_bounded_formula (DVec.cons y xs) ϕ DVec.nil := by
  -- Key: x =ᴮ y = ⨅ m : Fin (n+1), (V β).eq ((x::xs)[m]) ((y::xs)[m])
  -- At m=0: eq(x,y) = x =ᴮ y; at m=succ k: eq(xs[k], xs[k]) = ⊤
  have hkey : x =ᴮ y = ⨅ (m : Fin (n + 1)),
      (V β).eq ((DVec.cons x xs).nth m.1 m.2) ((DVec.cons y xs).nth m.1 m.2) := by
    apply le_antisymm
    · apply le_iInf; intro ⟨m, hm⟩
      simp only [V_eq]
      cases m with
      | zero => simp [DVec.nth]
      | succ k =>
        show x =ᴮ y ≤ xs.nth k (Nat.lt_of_succ_lt_succ hm) =ᴮ xs.nth k (Nat.lt_of_succ_lt_succ hm)
        exact le_top.trans (bv_eq_refl _).symm.le
    · exact iInf_le _ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
  rw [hkey]
  exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ ϕ DVec.nil
lemma B_ext_right_realize_bounded_formula {n : ℕ} (ϕ : bounded_formula L_ZFC (n + 2))
    (xs : DVec (V β) n) (x y z : V β) :
    x =ᴮ y ⊓ boolean_realize_bounded_formula (DVec.cons z (DVec.cons x xs)) ϕ DVec.nil ≤
    boolean_realize_bounded_formula (DVec.cons z (DVec.cons y xs)) ϕ DVec.nil := by
  -- Key: x =ᴮ y = ⨅ m : Fin (n+2), eq((z::x::xs)[m], (z::y::xs)[m])
  -- At m=0: eq(z,z)=⊤; at m=1: eq(x,y)=x=ᴮy; at m=succ(succ k): eq(xs[k],xs[k])=⊤
  have hkey : x =ᴮ y = ⨅ (m : Fin (n + 2)),
      (V β).eq ((DVec.cons z (DVec.cons x xs)).nth m.1 m.2)
               ((DVec.cons z (DVec.cons y xs)).nth m.1 m.2) := by
    apply le_antisymm
    · apply le_iInf; intro ⟨m, hm⟩
      simp only [V_eq]
      cases m with
      | zero =>
        show x =ᴮ y ≤ z =ᴮ z
        exact le_top.trans (bv_eq_refl _).symm.le
      | succ k =>
        cases k with
        | zero => simp [DVec.nth]
        | succ k' =>
          show x =ᴮ y ≤ xs.nth k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm)) =ᴮ
               xs.nth k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm))
          exact le_top.trans (bv_eq_refl _).symm.le
    · exact iInf_le _ (⟨1, by omega⟩ : Fin (n + 2))
  rw [hkey]
  exact boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V β)) _ _ ϕ DVec.nil
private lemma realize_lift2_at2 {n} (ϕ : bounded_formula L_ZFC (n + 2))
    (v : DVec (V β) n) (x y z₁ z₂ : V β) :
    boolean_realize_bounded_formula
      (DVec.cons x (DVec.cons y (DVec.cons z₁ (DVec.cons z₂ v)))) (ϕ ↑ᶠᵇ' 2 # 2) DVec.nil =
    boolean_realize_bounded_formula (DVec.cons x (DVec.cons y v)) ϕ DVec.nil := by
  rw [bounded_preformula.eq (lift2_helper ϕ (k := 0) 2)]
  rw [boolean_realize_formula_insert_lift2 (DVec.cons z₂ v) x y z₁ (ϕ ↑ᶠᵇ' 1 # 2)]
  exact boolean_realize_formula_insert_lift2 v x y z₂ ϕ

private lemma realize_lift3_at2 {n} (ϕ : bounded_formula L_ZFC (n + 2))
    (v : DVec (V β) n) (x y z₁ z₂ z₃ : V β) :
    boolean_realize_bounded_formula
      (DVec.cons x (DVec.cons y (DVec.cons z₁ (DVec.cons z₂ (DVec.cons z₃ v))))) (ϕ ↑ᶠᵇ' 3 # 2) DVec.nil =
    boolean_realize_bounded_formula (DVec.cons x (DVec.cons y v)) ϕ DVec.nil := by
  rw [bounded_preformula.eq (lift2_helper ϕ (k := 1) 2)]
  rw [boolean_realize_formula_insert_lift2 (DVec.cons z₂ (DVec.cons z₃ v)) x y z₁ (ϕ ↑ᶠᵇ' 2 # 2)]
  exact realize_lift2_at2 ϕ v x y z₂ z₃

lemma bSet_models_collection {n} (ϕ : bounded_formula L_ZFC (n + 2)) :
    ⊤ ⊩[V β] axiom_of_collection ϕ := by
  change ⊤ ≤ _
  simp only [axiom_of_collection, boolean_realize_sentence_bd_alls]
  apply le_iInf
  intro xs
  match xs with
  | DVec.cons u xs' =>
    simp only [boolean_realize_bounded_formula, boolean_realize_bounded_formula_and,
               boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_mem',
               boolean_realize_bounded_term, DVec.nth, V_forall, V_exists, V_eq,
               boolean_realize_formula_insert_lift2, realize_lift2_at2, realize_lift3_at2,
               boolean_realize_subst_formula0]
    -- After simp, goal should be `⊤ ≤ realize (cons u xs') (imp ... (∃ ...))`
    -- with the formula bodies being  ϕ.eval at appropriate env
    -- ψ a b := boolean_realize (b :: a :: xs') ϕ  matches the role of ϕ in bSet_axiom_of_collection
    have hcoll := bSet_axiom_of_collection
        (fun a b : bSet β =>
          boolean_realize_bounded_formula (DVec.cons b (DVec.cons a xs')) ϕ DVec.nil)
        (fun x y z => by
          -- need: x =ᴮ y ⊓ realize (x :: z :: xs') ϕ ≤ realize (y :: z :: xs') ϕ
          -- (ψ z x → ψ z y means varying position 0 of cons-cons)
          exact B_ext_left_realize_bounded_formula ϕ (DVec.cons z xs') x y)
        (fun x y z => by
          -- need: x =ᴮ y ⊓ realize (z :: x :: xs') ϕ ≤ realize (z :: y :: xs') ϕ
          exact B_ext_right_realize_bounded_formula ϕ xs' x y z)
    have hu := hcoll.trans (iInf_le _ u)
    -- Try to match goal
    convert hu using 0
-- axiom of union: ∀ u x, x ∈ ⋃u ↔ ∃ y ∈ u, x ∈ y


lemma bSet_models_union : ⊤ ⊩[V β] axiom_of_union := by
  change ⊤ ≤ _
  simp only [axiom_of_union, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_and,
             boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_term_Union', boolean_realize_bounded_term, DVec.nth,
             V_forall, V_exists, V_eq]
  apply le_iInf; intro u; apply le_iInf; intro x
  -- goal: ⊤ ≤ bihimp (x ∈ bv_union u) (⨆ y, y ∈ u ⊓ x ∈ y)
  have heq : x ∈ᴮ bv_union u = ⨆ y, y ∈ᴮ u ⊓ x ∈ᴮ y :=
    le_antisymm ((bv_union_spec_split u (Γ := x ∈ᴮ bv_union u) x).mp le_rfl)
                ((bv_union_spec_split u (Γ := ⨆ y, y ∈ᴮ u ⊓ x ∈ᴮ y) x).mpr le_rfl)
  rw [heq, bihimp_self]
-- axiom of powerset: ∀ z y, y ∈ P(z) ↔ ∀ x ∈ y, x ∈ z


lemma bSet_models_powerset : ⊤ ⊩[V β] axiom_of_powerset := by
  change ⊤ ≤ _
  simp only [axiom_of_powerset, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_term_Powerset', boolean_realize_bounded_term, DVec.nth,
             V_forall, V_eq]
  apply le_iInf; intro z; apply le_iInf; intro y
  -- goal: ⊤ ≤ bihimp (y ∈ bv_powerset z) (⨅ x, x ∈ y ⟹ x ∈ z)
  rw [← subset_unfold']
  -- goal: ⊤ ≤ bihimp (y ∈ bv_powerset z) (y ⊆ z)
  have heq : y ∈ᴮ bv_powerset z = y ⊆ᴮ z :=
    le_antisymm (bv_powerset_spec.mpr le_rfl) (bv_powerset_spec.mp le_rfl)
  rw [heq, bihimp_self]
-- axiom of infinity (src/zfc.lean:332-347)


lemma bSet_models_infinity : ⊤ ⊩[V β] axiom_of_infinity := by
  change ⊤ ≤ _
  simp only [axiom_of_infinity, boolean_realize_sentence_all,
             boolean_realize_bounded_formula, boolean_realize_bounded_formula_and,
             boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_not,
             boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula_subset',
             boolean_realize_bounded_term_emptyset', boolean_realize_bounded_term_omega',
             boolean_realize_bounded_term, DVec.nth, Ord_f_is_Ord,
             V_forall, V_exists, V_eq]
  -- Goal: ⊤ ≤ ((∅ ∈ᴮ ω ⊓ ⨅ x, x ∈ᴮ ω ⟹ ⨆ y, y ∈ᴮ ω ⊓ x ∈ᴮ y) ⊓
  --            (⨆ α, Ord α ⊓ ω =ᴮ α)) ⊓
  --           (⨅ α, Ord α ⟹ ((∅ ∈ᴮ α ⊓ ⨅ x, x ∈ᴮ α ⟹ ⨆ y, y ∈ᴮ α ⊓ x ∈ᴮ y) ⟹ ω ⊆ α))
  refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_
  · -- ∅ ∈ᴮ ω
    exact le_trans bSet_axiom_of_infinity' inf_le_left
  · -- ⨅ x, x ∈ᴮ ω ⟹ ⨆ y, y ∈ᴮ ω ⊓ x ∈ᴮ y
    exact le_trans bSet_axiom_of_infinity' inf_le_right
  · -- ⨆ α, Ord α ⊓ ω =ᴮ α
    apply le_iSup_of_le bSet.omega
    exact le_inf Ord_omega (bv_eq_refl _).symm.le
  · -- ⨅ α, Ord α ⟹ (is_limit α ⟹ ω ⊆ α)
    -- This is omega_least_is_limit
    -- is_limit α = ∅ ∈ᴮ α ⊓ ⨅ x, x ∈ᴮ α ⟹ ⨆ y, y ∈ᴮ α ⊓ x ∈ᴮ y
    -- The goal matches omega_least_is_limit directly
    exact le_trans le_top omega_least_is_limit
-- axiom of regularity: ∀ x, x ≠ ∅ → ∃ y ∈ x, ∀ z ∈ x, z ∉ y


lemma bSet_models_regularity : ⊤ ⊩[V β] axiom_of_regularity := by
  change ⊤ ≤ _
  simp only [axiom_of_regularity, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_mem', boolean_realize_bounded_term_emptyset',
             boolean_realize_bounded_formula_not, boolean_realize_bounded_formula_ex,
             boolean_realize_bounded_formula_and, boolean_realize_bounded_term, DVec.nth,
             V_forall, V_exists, V_eq]
  apply le_iInf; intro x
  rw [← _root_.deduction]
  -- goal: ⊤ ⊓ (x =ᴮ ∅)ᶜ ≤ ⨆ y, y ∈ x ⊓ (⨅ z, z ∈ x ⟹ (z ∈ y)ᶜ)
  rw [top_inf_eq]
  -- goal: (x =ᴮ ∅)ᶜ ≤ ⨆ y, y ∈ x ⊓ (⨅ z, z ∈ x ⟹ (z ∈ y)ᶜ)
  exact bSet_axiom_of_regularity x le_rfl
-- Zorn's lemma (src/zfc.lean:363-376)


lemma bSet_models_Zorn : ⊤ ⊩[V β] zorns_lemma := by
  change ⊤ ≤ _
  simp only [zorns_lemma, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_not, boolean_realize_bounded_formula_and,
             boolean_realize_bounded_formula_ex, boolean_realize_bounded_formula_or,
             boolean_realize_bounded_formula_subset', boolean_realize_bounded_formula_mem',
             boolean_realize_bounded_term_emptyset', boolean_realize_bounded_term_Union',
             boolean_realize_bounded_term, DVec.nth, V_forall, V_exists, V_eq]
  -- After simp, goal should match bSet_zorns_lemma' exactly
  exact bSet_zorns_lemma'
-- ============================================================
-- The ZFC theory (src/zfc.lean:378-399)
-- ============================================================

/-- The fundamental theorem of forcing: bSet β models all of ZFC. -/
theorem bSet_models_ZFC : ⊤ ⊩ₜ[V β] ZFC := by
  simp only [all_forced_in]
  apply le_iInf; intro f; apply le_iInf; intro hf
  simp only [ZFC, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
             Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and] at hf
  rcases hf with (hf | ⟨n, ϕ, rfl⟩)
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bSet_models_emptyset
    · exact bSet_models_ordered_pairs
    · exact bSet_models_extensionality
    · exact bSet_models_union
    · exact bSet_models_powerset
    · exact bSet_models_infinity
    · exact bSet_models_regularity
    · exact bSet_models_Zorn
  · exact bSet_models_collection _

-- ============================================================
-- Functional-relation formulas (src/zfc.lean:402-470)
-- ============================================================

-- ============================================================
-- The CH formula (src/zfc.lean:481-502)
-- ============================================================

lemma CH_f_is_CH : ⟦CH_f⟧[V β] = CH₂ := by
  -- L3 proof: simp [-substmax_bounded_formula, CH_f, CH₂, neg_supr, sup_assoc, h1, h2, lattice.imp]
  -- where h1, h2 reduce substmax/subst0 by refl.
  have h1 : ∀ x : V β, boolean_realize_bounded_formula (DVec.cons x DVec.nil)
      (substmax_bounded_formula at_most_f ω') DVec.nil =
      boolean_realize_bounded_formula
        (DVec.cons x (DVec.cons (bSet.omega : V β) DVec.nil)) at_most_f DVec.nil := by
    intro x; rfl
  have h2 : ∀ x : V β, boolean_realize_bounded_formula (DVec.cons x DVec.nil)
      (subst0_bounded_formula at_most_f (Powerset omega')) DVec.nil =
      boolean_realize_bounded_formula
        (DVec.cons (bv_powerset (bSet.omega : V β)) (DVec.cons x DVec.nil)) at_most_f DVec.nil := by
    intro x; rfl
  simp only [CH_f, boolean_realize_sentence_all, boolean_realize_bounded_formula,
             boolean_realize_bounded_formula_or, Ord_f_is_Ord, h1, h2, realize_at_most_f,
             imp, CH₂, compl_iSup, compl_inf, compl_compl, sup_assoc]
  -- `realize_at_most_f` is stated for `x y : V β`; the terms here mix
  -- `(V β).carrier` and `bSet β`, so rewrite at default transparency.
  refine iInf_congr fun x => ?_
  erw [realize_at_most_f, realize_at_most_f]

lemma CH_f_sound {Γ : β} : (Γ ⊩[V β] CH_f) ↔ Γ ≤ CH₂ := by
  change _ ≤ _ ↔ _ ≤ _
  rw [CH_f_is_CH]

-- ============================================================
-- CH is unprovable from ZFC (src/zfc.lean:508-536)
-- ============================================================

open PSet Cardinal

section CH_unprovable

local notation "𝔹" => 𝔹_cohen

end CH_unprovable

open collapse_algebra

section neg_CH_unprovable

end neg_CH_unprovable

-- ============================================================
-- CH as a first-order formula (src/zfc.lean:538-552)
-- ============================================================

section CH_formula_sec

end CH_formula_sec
end Mod_Flypitch4_Zfc

section Mod_Flypitch4_ForcingRandom
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Forcing ¬CH with the ℵ₂-random algebra.
-/

/-!
# Forcing `¬CH` with the `ℵ₂`-random algebra

Flypitch proves the unprovability of `CH` from `ZFC` by exhibiting a Boolean-valued model
`V 𝔹_cohen` of `ZFC` in which `CH` fails, where `𝔹_cohen` is the Cohen algebra (the regular
open algebra of `2^(ℵ₂ × ω)`).  This file gives an *alternative* consistency proof of `¬CH`,
using the `ℵ₂`-random algebra `𝔹_random` (the measure algebra of the product measure on
`2^(ℵ₂ × ω)`, see `RandomAlgebra.lean`) instead.

The argument is organised as follows.

* `bSet.neg_CH_of_CCC_of_indep`: an abstract version of the "`¬CH` in the Boolean-valued
  model" argument.  For *any* nontrivial complete Boolean algebra `𝔹` satisfying the countable
  chain condition, and any family `χ : ℵ₂ → ℕ → 𝔹` of "independent bits" (in the sense that for
  `ν₁ ≠ ν₂` the Boolean value of `∀ n, χ ν₁ n ↔ χ ν₂ n` is `⊥`), `V 𝔹 ⊨ ¬CH`.  The `ccc` gives
  cardinal preservation (`ω < ℵ₁ < ℵ₂` in `V 𝔹`) exactly as in the Cohen case, and the bits give
  `ℵ₂` pairwise distinct subsets of `ω`, hence an injection `ℵ₂ ↪ 𝒫(ω)`.

  (The Cohen proof in `Forcing.lean` is the special case where `𝔹` is the Cohen algebra and
  `χ ν n` is the principal open set determined by `(ν, n)`; here we do not refactor that proof
  but re-prove the abstract statement.)

* `bSet.neg_CH₂_random`, `V_𝔹_random_models_neg_CH`, `CH_f_unprovable_random`: the
  instantiation with the random algebra, using `𝔹_random_CCC` and
  `RandomAlgebra.iInf_biimp_χ_eq_bot`.
-/

open scoped Cardinal
open Flypitch

universe u

namespace bSet

/-! ### Cardinal inequalities from the countable chain condition

These are the proofs of `cardinal_inequality_of_regular`, `aleph0_lt_aleph1_bSet` and
`aleph1_lt_aleph2_bSet` from `Forcing.lean`, which only use `𝔹_CCC` about the Cohen algebra,
re-done for an arbitrary `𝔹` satisfying `CCC`. -/

section cardinal_inequalities

variable {𝔹 : Type u} [NontrivialCompleteBooleanAlgebra 𝔹] (H_ccc : CCC 𝔹)

include H_ccc in
lemma aleph0_lt_aleph1_bSet_of_CCC : (⊤ : 𝔹) ≤
    (larger_than omega (check (PSet.card_ex (Cardinal.aleph 1))))ᶜ := by
  apply le_neg_of_inf_eq_bot
  rw [inf_comm, eq_bot_iff]
  by_contra H_nonzero
  rw [← bot_lt_iff_not_le_bot] at H_nonzero
  rcases AE_of_check_larger_than_check H_nonzero (le_trans inf_le_right (le_refl _))
    (PSet.exists_mem_of_regular PSet.is_regular_aleph_one) with ⟨f, Hf⟩
  obtain ⟨g, g_spec⟩ := Classical.axiomOfChoice Hf
  suffices h : ¬ CCC 𝔹 from absurd H_ccc h
  have H_omega_card : #(PSet.omega.Type) = Cardinal.aleph0 := PSet.mk_omega_eq_mk_omega
  have H_aleph1_card : #((PSet.card_ex (Cardinal.aleph 1)).Type) = Cardinal.aleph 1 :=
    @PSet.mk_type_mk_eq'' (Cardinal.aleph 1) (Cardinal.aleph0_le_aleph 1)
  have H_inf₁ : Cardinal.aleph0 ≤ #(PSet.omega.Type) := H_omega_card.symm ▸ le_refl _
  have H_lt₁ : #(PSet.omega.Type) < #((PSet.card_ex (Cardinal.aleph 1)).Type) := by
    rw [H_omega_card, H_aleph1_card]; exact Cardinal.aleph0_lt_aleph_one
  have H_inj₂₁ : ∀ i j, i ≠ j →
      ¬ PSet.Equiv ((PSet.card_ex (Cardinal.aleph 1)).Func i)
                   ((PSet.card_ex (Cardinal.aleph 1)).Func j) :=
    fun i j h => PSet.ordinalMk_inj _ _ _ h
  have H_ex : ∃ ξ : PSet.omega.Type, Cardinal.aleph0 < #↥(g⁻¹' {ξ}) :=
    uncountable_fiber_of_regular' (Cardinal.aleph 0) (Cardinal.aleph 1)
      (Cardinal.aleph0_le_aleph 0)
      (by rw [Cardinal.aleph_lt_aleph]; exact zero_lt_one)
      PSet.is_regular_aleph_one.cof_ord
      PSet.omega.Type (H_omega_card.trans Cardinal.aleph_zero.symm)
      (PSet.card_ex (Cardinal.aleph 1)).Type H_aleph1_card g
  exact not_CCC_of_uncountable_fiber PSet.omega (PSet.card_ex (Cardinal.aleph 1))
    H_inf₁ H_lt₁ H_inj₂₁ f g g_spec H_ex

end cardinal_inequalities

/-! ### Reals from independent bits

Given a family of "bits" `χ : ℵ₂ → ℕ → 𝔹`, we form the `ℵ₂` names
`indep_real.mk χ ν = {n ∈ ω | χ ν n}` for subsets of `ω`.  If the bits are *independent* in the
sense that `⨅ n, (χ ν₁ n ⇔ χ ν₂ n) = ⊥` for `ν₁ ≠ ν₂`, these names are pairwise distinct
(with Boolean value `⊤`). -/

section indep_real

-- `PSet.pSet_aleph2 : PSet.{0}`, so this section is at universe level `0`.
variable {𝔹 : Type} [NontrivialCompleteBooleanAlgebra 𝔹]

namespace indep_real

variable (χ : (check (PSet.pSet_aleph2) : bSet 𝔹).type → ℕ → 𝔹)

end indep_real

end indep_real

/-! ### The random algebra forces `¬CH` -/

section random

local notation "𝔹" => 𝔹_random

end random

end bSet

/-! ### `CH` is unprovable from `ZFC` — via the random algebra -/

open Fol bSet

instance V_𝔹_random_nonempty : Nonempty (V 𝔹_random) := ⟨bSet.empty⟩
end Mod_Flypitch4_ForcingRandom


