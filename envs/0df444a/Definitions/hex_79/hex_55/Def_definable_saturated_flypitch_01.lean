-- Prove2me | Definitions.hex_79.hex_55.Def_definable_saturated_flypitch_01
-- name    : definable_saturated_flypitch_01
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:47:10.457172+00:00
-- url     : https://prove2.me/theorems/79554eef-a43f-5f0b-b251-4185a5be3a82
-- title:
--   Definable saturated arithmetic: Flypitch4 Boolean-valued forcing supplement (01)
-- statement:
--   Supplementary Boolean-valued set theory and forcing lemmas from `Flypitch4` (not already present in `Def_CH_Cohen_Library01`–`10`) required for the relative consistency of CH with a parameter-free definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   This bundle extends `Def_CH_Cohen_Library10` with declarations from: Flypitch4.ToMathlib, Flypitch4.Fol, Flypitch4.MeasureAlgebra.
--
--   **Formalization Note.** Ported under Apache-2.0 from Jesse Han and Floris van Doorn's Flypitch, Ian Klatzco's Lean 4 port, and Elliot Glazer's `erdos501` (`218d1c1e46f77d4db80e566d1721782e85b94a17`).
-- source:
--   https://github.com/elliotglazer/erdos501/tree/218d1c1e46f77d4db80e566d1721782e85b94a17/Flypitch4

import Definitions.hex_57.hex_c8.Def_CH_Cohen_Library10
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Order.CompleteBooleanAlgebra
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

section Mod_Flypitch4_ToMathlib
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/to_mathlib.lean -/


universe u v w w'

/-! ## Lean 3 → Lean 4 Port: Renames and Drops

### Renames (for downstream file porters, search counts in src/)

1. `imp_self` → `ba_imp_self` (renamed to avoid collision with Lean 4 core `imp_self`)
   - Call sites: `src/henkin.lean:210`, `src/fol.lean:2097` (2 sites)

2. `le_trans'` → `le_trans_inf` (renamed to avoid collision with mathlib4 `ge_trans` alias and
   Lean 4 core `le_trans'` for lists)
   - Call sites: `src/bfol.lean:706`, `src/bvm.lean:64`, `:2475`, `:2481`,
   `src/bvm_extras.lean:2121`, `:2124` (6 sites)

3. `mk_union_le` → `mk_union_le_impl` (kept as wrapper; mathlib4 has `Cardinal.mk_union_le`)
   - Call site: `src/collapse.lean:570` — when collapse is ported, prefer
   `Cardinal.mk_union_le` over our wrapper

4. `nontrivial.bot_lt_top` → `nontrivial_bot_lt_top` (flattened from sub-namespace dot notation;
   class accessor pattern changes in Lean 4)
   - Call sites: `src/bfol.lean:790`, `src/bvm.lean:1596`, `src/zfc.lean:519`, `:534` (4 sites)

### Drops (declarations removed because they exist in mathlib4)

1. `congr1` and `rexact` tactics (src/to_mathlib.lean:492-510)
   - `congr1` was a custom tactic used in ~10 downstream Lean 3 proof sites
   - In Lean 4, `congr 1` (with a space) is a built-in tactic
   - When porting `fol`, `henkin`, `language_extension`, etc., translate `congr1` (no space) to
   `congr 1` (with space) inline rather than re-implementing

2. `complete_degenerate_boolean_algebra` (src/to_mathlib.lean:756)
   - Replaced by mathlib4's `PUnit.instCompleteBooleanAlgebra` in
   `Mathlib/Order/CompleteBooleanAlgebra.lean`
   - No downstream `src/` file uses this directly
-/

/-!
## function namespace

`Function.Injective.ne_iff` already exists in mathlib4. No redeclaration needed.
-/

/-! ## dvector type and namespace -/

namespace DVec

variable {α : Type u} {β : Type v} {γ : Type w} {n : ℕ}

protected def nth' {n : ℕ} (xs : DVec α n) (m : Fin n) : α := xs.nth m.1 m.2

end DVec

/-! ## set namespace -/

namespace Set

-- subset_sInter_iff is already in Mathlib as Set.subset_sInter_iff

end Set

/-! ## topological_space section -/

section TopologicalSpace

open TopologicalSpace Set Filter

variable {α : Type u} {β : Type v}
variable [t : TopologicalSpace α] [TopologicalSpace β]

end TopologicalSpace

/-! ## ordinal namespace -/

namespace Ordinal

variable {σ : Type*}

end Ordinal

/-! ## cardinal namespace -/

namespace Cardinal

open scoped Cardinal

-- Note: Cardinal.mk_union_le already exists in mathlib4 (explicit args version).
-- Downstream files use `mk_union_le` with implicit args; that's directly served
-- by the mathlib4 version since Lean can infer the args. No redeclaration needed.
-- The alias below makes it available for direct call without name conflicts:


theorem exists_mem_compl_of_mk_lt_mk {α} (P : Set α) (H_lt : #P < #α) : ∃ x : α, x ∈ Pᶜ := by
  by_contra h
  push_neg at h
  have ha : ∀ x, x ∈ P := fun x => by_contra (fun hx => h x hx)
  have : #α ≤ #P := Cardinal.mk_le_of_injective (f := fun x => (⟨x, ha x⟩ : P))
    (fun x y hxy => Subtype.mk.inj hxy)
  exact absurd H_lt (not_lt.mpr this)

theorem injection_of_mk_le {α β : Type u} (H_le : #α ≤ #β) : ∃ f : α → β, Function.Injective f :=
  let ⟨⟨f, hf⟩⟩ := (Cardinal.le_def α β).mp H_le
  ⟨f, hf⟩

end Cardinal

/-! ## nat namespace -/

namespace Nat

end Nat

/-! ## classical namespace (logic helpers) -/

namespace Classical

end Classical

/-! ## list namespace -/

namespace List

end List

/-! ## additional nat lemmas -/

namespace Nat

end Nat

/-! ## misc prop lemmas -/

/-! ## additional set lemmas -/

namespace Set

variable {α : Type u} {β : Type v} {γ : Type w}

end Set

/-! ## nonempty namespace -/

namespace Nonempty

variable {α : Sort u} {β : Sort v}

end Nonempty

/-! ## arity' type and namespace -/

namespace Arity'

end Arity'

/-! ## Miscellaneous lemmas -/

/-! ## Boolean algebra / lattice helpers -/

-- iSup/iInf distributivity (aliases for Lean 4 mathlib names)
theorem inf_iSup_eq' {α ι : Type*} [CompleteDistribLattice α] {a : α} {s : ι → α} :
    a ⊓ (⨆ (i : ι), s i) = ⨆ (i : ι), a ⊓ s i :=
  inf_iSup_eq a s

theorem iSup_inf_eq' {α ι : Type*} [CompleteDistribLattice α] {a : α} {s : ι → α} :
    (⨆ (i : ι), s i) ⊓ a = ⨆ (i : ι), (s i ⊓ a) := by
  rw [inf_comm, inf_iSup_eq']; simp_rw [inf_comm]

-- Aliases without `@[simp]`: mathlib4's `inf_idem`/`sup_idem` already carry `@[simp]`,
-- so adding `@[simp]` here would create duplicate rewrite rules.

-- Note: bot_lt_iff_not_le_bot and lt_top_iff_not_top_le already exist in mathlib4

theorem false_of_bot_lt_and_le_bot {α} [Preorder α] [OrderBot α] {a : α}
    (H_lt : ⊥ < a) (H_le : a ≤ ⊥) : False :=
  absurd H_le (bot_lt_iff_not_le_bot.mp H_lt)
open scoped Flypitch

theorem biimp_mp {α : Type*} [BooleanAlgebra α] {a₁ a₂ : α} : biimp a₁ a₂ ≤ imp a₁ a₂ :=
  inf_le_left

theorem biimp_mpr {α : Type*} [BooleanAlgebra α] {a₁ a₂ : α} : biimp a₁ a₂ ≤ imp a₂ a₁ :=
  inf_le_right

theorem biimp_comm {α : Type*} [BooleanAlgebra α] {a₁ a₂ : α} : biimp a₁ a₂ = biimp a₂ a₁ := by
  unfold biimp; rw [inf_comm]

theorem biimp_symm {α : Type*} [BooleanAlgebra α] {a₁ a₂ : α} {Γ : α} :
    Γ ≤ biimp a₁ a₂ ↔ Γ ≤ biimp a₂ a₁ := by rw [biimp_comm]

-- Note: Lean 4 already has a `imp_self` in core; use `ba_imp_self` for Boolean algebra version

theorem inf_eq_of_le {α : Type*} [DistribLattice α] {a b : α} (h : a ≤ b) : a ⊓ b = a :=
  le_antisymm inf_le_left (le_inf le_rfl h)

theorem le_of_sub_eq_bot {α : Type*} [BooleanAlgebra α] {a b : α} (h : bᶜ ⊓ a = ⊥) : a ≤ b := by
  rw [inf_comm] at h
  exact disjoint_compl_right_iff.mp (disjoint_iff.mpr h)

theorem le_neg_of_inf_eq_bot {α : Type*} [BooleanAlgebra α] {a b : α} (h : b ⊓ a = ⊥) :
    a ≤ bᶜ := by
  apply le_of_sub_eq_bot; rwa [compl_compl]

theorem sub_eq_bot_of_le {α : Type*} [BooleanAlgebra α] {a b : α} (h : a ≤ b) : bᶜ ⊓ a = ⊥ := by
  rw [← inf_eq_of_le h, inf_comm, inf_assoc, inf_compl_eq_bot, inf_bot_eq]

theorem deduction_simp {α : Type*} [BooleanAlgebra α] {a b c : α} :
    a ≤ imp b c ↔ a ⊓ b ≤ c := deduction.symm

-- Aliases without `@[simp]`: mathlib4's `iSup_option`/`iInf_option` already carry `@[simp]`.

theorem supr_max_of_bounded' {α β : Type*} [CompleteLattice β] {A : α → β} {b c : β}
    {h : b ≤ ⨆ (a : α), A a} {h_lt : c < b} {h_bounded : ∀ a : α, ¬b ≤ A a → A a ≤ c} :
    ∃ x : α, b ≤ A x := by
  by_contra h'
  push_neg at h'
  have : b ≤ c := le_trans h (iSup_le (fun a => h_bounded a (h' a)))
  exact absurd (lt_of_lt_of_le h_lt this) (lt_irrefl c)

theorem supr_eq_Gamma_max {α β : Type*} [CompleteLattice β] {A : α → β} {Γ : β}
    (h_nonzero : ⊥ < Γ) (h_Γ : Γ ≤ ⨆ a, A a)
    (h_bounded : ∀ a, ¬Γ ≤ A a → A a = ⊥) : ∃ x : α, Γ ≤ A x := by
  apply supr_max_of_bounded' (h := h_Γ) (h_lt := h_nonzero)
  intro a H; exact (h_bounded a H).symm ▸ bot_le

-- Note: le_trans' already exists in Mathlib (as alias for ge_trans)
-- Use le_trans_inf for our version

theorem bv_absurd {β} [BooleanAlgebra β] {Γ : β} (b : β) (H₁ : Γ ≤ b) (H₂ : Γ ≤ bᶜ) :
    Γ ≤ ⊥ :=
  le_trans (le_inf H₁ H₂) inf_compl_eq_bot.le

theorem nonzero_wit {β : Type*} [CompleteLattice β] {ι : Type*} {s : ι → β} :
    (⊥ < ⨆ i, s i) → ∃ j, ⊥ < s j := by
  intro H
  by_contra h
  push_neg at h
  simp only [bot_lt_iff_ne_bot, ne_eq, not_not] at h
  have key : ⨆ i, s i = ⊥ :=
    le_antisymm (iSup_le (fun j => (h j).le)) bot_le
  exact absurd (key ▸ H) (lt_irrefl ⊥)

theorem nonzero_inf_of_nonzero_le_supr {α : Type*} [CompleteDistribLattice α] {ι : Type*}
    {s : ι → α} {Γ : α} (H_nonzero : ⊥ < Γ) (H : Γ ≤ ⨆ i, s i) : ∃ i, ⊥ < Γ ⊓ s i := by
  by_contra H'
  push_neg at H'
  simp only [bot_lt_iff_not_le_bot, not_not] at H'
  have H_absorb : Γ ⊓ ⨆ (i : ι), s i = Γ :=
    le_antisymm inf_le_left (le_inf le_rfl H)
  have : Γ ⊓ ⨆ (i : ι), s i ≤ ⊥ := by
    rw [inf_iSup_eq']; exact iSup_le H'
  rw [H_absorb] at this
  exact absurd (lt_of_lt_of_le H_nonzero this) (lt_irrefl ⊥)

theorem nonzero_wit' {β : Type*} [CompleteDistribLattice β] {ι : Type*} {s : ι → β} {Γ : β}
    (H_nonzero : ⊥ < Γ) (H_le : Γ ≤ ⨆ i, s i) : ∃ j, ⊥ < s j ⊓ Γ := by
  obtain ⟨j, hj⟩ := nonzero_inf_of_nonzero_le_supr H_nonzero H_le
  exact ⟨j, by rwa [inf_comm]⟩

theorem bv_by_contra {𝔹} [BooleanAlgebra 𝔹] {Γ b : 𝔹} (H : Γ ≤ imp bᶜ ⊥) : Γ ≤ b := by
  simpa [imp] using H

/-! ## tactic.interactive section — DEFERRED

  The tactic extensions (bv_intro, bv_cases_at, bv_or_elim_at, specialize_context,
  bv_split, bv_and_intro, bv_imp_elim_at, bv_mp, bv_imp_intro, bv_split_goal,
  bv_or_inr, bv_or_inl, bv_contradiction, tidy_context, bv_exfalso,
  bv_cases_on, bv_exists_intro, bv_specialize_at, bv_to_pi, bv_to_pi') need
  a complete rewrite for Lean 4's macro/elab system.

  These are deferred until downstream files actually need them.
  - Main block: See src/to_mathlib.lean:1252-1684 for the original definitions.
  - Early block also deferred: src/to_mathlib.lean:492-510 contained `congr1` and `rexact`
    tactics. `congr1` is used in roughly 10 downstream Lean 3 proof sites. In Lean 4,
    `congr 1` (with a space) is a built-in tactic, so when porting `fol`, `henkin`,
    `language_extension`, etc., translate `congr1` (no space) to `congr 1` (with space)
    inline rather than re-implementing the tactic.
-/

-- with_h_asms helper definition


/-! ### Compatibility shims for newer Mathlib (port to Mathlib 355bc1e, 2026-08) -/
end Mod_Flypitch4_ToMathlib

section Mod_Flypitch4_Fol
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
/- Lean 4 port of src/fol.lean (lines 23-508): Language, preterm, term-level material. -/


universe u v

namespace Fol

/-! ## Valuation helpers (subst_realize) -/

/-! ## Language -/

variable (L : Language.{u})

/-! ## preterm and term -/

variable {L}

namespace preterm

end preterm

-- term.rec: custom recursion principle via structural recursion

/-! ## lift_term_at — lifting variables -/

/-! ## subst_term — substitution -/

/-! ## preformula and formula -/

-- Switch L back to explicit so that `preformula L l` works in type signatures.
-- (After "variable {L}" at line 103, writing "preformula l" has ambiguous L in type positions.)
variable (L)

-- formula: formula L is the type of first-order formulas over language L.


variable {L}

/-! ## lift_formula_at — lifting variables in formulas -/

lemma lift_formula_at2_medium : ∀ {l} (f : @preformula L l) (n n') {m m'}, m ≤ m' → m' ≤ m + n →
    lift_formula_at (lift_formula_at f n m) n' m' = lift_formula_at f (n + n') m
  | _, preformula.falsum, _, _, _, _, _, _ => rfl
  | _, preformula.equal t₁ t₂, n, n', m, m', H₁, H₂ => by
      simp [lift_formula_at, lift_term_at2_medium, H₁, H₂]
  | _, preformula.rel R, _, _, _, _, _, _ => rfl
  | _, preformula.apprel f t, n, n', m, m', H₁, H₂ => by
      simp only [lift_formula_at, lift_term_at2_medium t n' H₁ H₂]
      exact congrArg₂ preformula.apprel (lift_formula_at2_medium f n n' H₁ H₂) rfl
  | _, preformula.imp f₁ f₂, n, n', m, m', H₁, H₂ => by
      simp only [lift_formula_at]
      exact congrArg₂ preformula.imp
        (lift_formula_at2_medium f₁ n n' H₁ H₂)
        (lift_formula_at2_medium f₂ n n' H₁ H₂)
  | _, preformula.all f, n, n', m, m', H₁, H₂ => by
      simp only [lift_formula_at]
      exact congrArg preformula.all
        (lift_formula_at2_medium f n n' (Nat.add_le_add_right H₁ 1)
          (by omega))

/-! ## subst_formula — substitution into formulas -/

/-! ## count_quantifiers and quantifier_free -/

/-! ## prf — the proof system (src/fol.lean lines 816-824) -/

/-! ## Derived proof rules (src/fol.lean lines 832-1103) -/

/-! ## Theory and consistency (src/fol.lean lines 1105-) -/

/-! ## Structure — L-structures (src/fol.lean line 1109) -/

variable (L)

variable {L}

/-! ## realize_term — realization of terms in a structure -/

/-! ## realize_formula — satisfaction relation -/

lemma realize_formula_subst0 {S : Structure L} {l} (v : ℕ → S) (f : @preformula L l)
    (s : term L) (xs : DVec S l) :
    realize_formula (subst_realize v (realize_term v s DVec.nil) 0) f xs ↔
    realize_formula v (subst_formula f s 0) xs := by
  have h := realize_formula_subst v 0 f s
  simp only [lift_term_zero] at h
  exact h xs

lemma realize_formula_subst_lift {S : Structure L} :
    ∀ {l} (v : ℕ → S) (x : S) (m : ℕ) (f : @preformula L l) (xs : DVec S l),
    realize_formula (subst_realize v x m) (lift_formula_at f 1 m) xs = realize_formula v f xs
  | _, _, _, _, preformula.falsum, _ => rfl
  | _, v, x, m, preformula.equal t₁ t₂, _ => by
      simp [realize_formula, realize_term_subst_lift]
  | _, _, _, _, preformula.rel _, _ => rfl
  | _, v, x, m, preformula.apprel f t, xs => by
      simp only [realize_formula, lift_formula_at, realize_term_subst_lift]
      exact realize_formula_subst_lift v x m f _
  | _, v, x, m, preformula.imp f₁ f₂, xs => by
      simp only [realize_formula, lift_formula_at]
      exact propext (Iff.imp
        (Iff.of_eq (realize_formula_subst_lift v x m f₁ xs))
        (Iff.of_eq (realize_formula_subst_lift v x m f₂ xs)))
  | _, v, x, m, preformula.all f, _ => by
      simp only [realize_formula, lift_formula_at]
      apply propext
      apply forall_congr'
      intro x'
      rw [propext (realize_formula_congr (fun k => subst_realize2_0 v x' x m k) (lift_formula_at f 1 (m + 1)) DVec.nil)]
      exact Iff.of_eq (realize_formula_subst_lift (subst_realize v x' 0) x (m + 1) f DVec.nil)

/-! ## Semantic notions — satisfaction and models -/

/-! ## Soundness (src/fol.lean lines 1247-1261) -/

lemma formula_soundness {Γ : Set (formula L)} {A : formula L} (H : Γ ⊢ A) : Γ ⊨ A := by
  intro S
  induction H with
  | axm h => intro v hΓ; exact hΓ _ h
  | impI _ ih =>
    intro v hΓ ha
    apply ih
    intro f hf
    rcases hf with rfl | hf
    · exact ha
    · exact hΓ f hf
  | impE A _ _ ih₁ ih₂ => intro v hΓ; exact ih₁ v hΓ (ih₂ v hΓ)
  | falsumE _ ih =>
    intro v hΓ
    by_contra ha
    apply ih v
    intro f hf
    rcases hf with rfl | hf
    · exact ha
    · exact hΓ f hf
  | allI _ ih =>
    intro v hΓ x
    apply ih
    intro f hf
    rcases hf with ⟨f', hf', rfl⟩
    rw [realize_formula_subst_lift v x 0 f']
    exact hΓ f' hf'
  | allE₂ A t _ ih =>
    intro v hΓ
    rw [← realize_formula_subst0]
    exact ih v hΓ (realize_term v t DVec.nil)
  | ref => intro v _; simp [realize_formula]
  | subst₂ s t f _ _ ih₁ ih₂ =>
    intro v hΓ
    have h' := ih₁ v hΓ
    simp only [realize_formula] at h'
    rw [← realize_formula_subst0, ← h', realize_formula_subst0]
    exact ih₂ v hΓ

/-! ## bounded_preterm, bounded_term, closed_preterm (src/fol.lean lines 1265-1660) -/

-- Bring L back to explicit so that bounded_preterm's constructors can refer to the
-- inductive type unambiguously (same pattern as Structure and formula above).
variable (L)

export bounded_preterm (bd_var bd_func bd_app)

variable {L}

namespace bounded_preterm

end bounded_preterm

namespace closed_preterm

end closed_preterm

/-! ### bounded_term.rec — custom recursion principle -/

/-! ### Lift and substitution — irrel lemmas -/

/-! ### realize_bounded_term -/

/-! ### lift_bounded_term_at — lifting bounded terms -/

/-! ### subst_bounded_term — substitution in bounded terms -/

/-! ### realize_bounded_term lemmas -/

/-! ## bounded_preformula, bounded_formula, presentence, sentence (src/fol.lean lines 1660-2200) -/

variable (L)

export bounded_preformula (bd_falsum bd_equal bd_rel bd_apprel bd_imp bd_all)

variable {L}

/-! ### bounded_preformula notations -/

-- Note: ≃ and ⟹ and ∀' are already declared for preformula/preterm above (scoped).
-- We overload them here for bounded_preformula. Since these are scoped notations,
-- we extend existing ones in the Fol namespace.

-- bd_falsum notation conflicts with preformula.falsum ⊥'; we use bd_falsum directly.
-- The bounded equality and implication will reuse the same notation symbols.

/-! ### bd_apps_rel -/

/-! ### namespace bounded_preformula -/

namespace bounded_preformula

end bounded_preformula

/-! ### namespace presentence -/

namespace presentence

end presentence

/-! ### Irrel lemmas for bounded formulas -/

/-! ### realize_bounded_formula -/

/-! ### realize_bounded_formula lemmas -/

-- Helper for realize_bounded_formula_iff: structural recursion over f

/-! ### bounded_formula_of_relation -/

/-! ### Recursors for bounded_preformula / bounded_formula (src/fol.lean lines 1984-2038) -/

/-! ### substmax_bounded_formula — substitute the max (last) variable -/

/-! ### realize_sentence lemmas -/

lemma realize_sentence_iff {S : Structure L} (v : ℕ → S) (f : sentence L) :
    realize_sentence S f ↔ realize_formula v f.fst DVec.nil := by
  apply realize_bounded_formula_iff
  intro k hk
  exact absurd hk (Nat.not_lt_zero k)

/-! ### lift_bounded_formula_at — lift bounded formulas -/

/-! ## Sentence theories (src/fol.lean lines 2233-2759) -/

/-! ### All-realize-sentence — a structure models a sentence theory -/

-- Use ⊨ₜ for "structure realizes a sentence theory" (distinct from existing ⊨ₛ)

lemma all_realize_sentence_of_subset {S : Structure L} {T₁ T₂ : SentTheory L}
    (H : S ⊨ₜ T₂) (h_sub : T₁ ⊆ T₂) : S ⊨ₜ T₁ :=
  fun _ hf => H (h_sub hf)

/-! ### ssatisfied — semantic consequence for sentence theories -/

-- Note: ⊨ₛ is already taken by satisfied_in; use ssatisfied directly.

/-! ### Connection between ssatisfied and satisfied -/

lemma ssatisfied_of_satisfied {T : SentTheory L} {f : sentence L}
    (H : T.fst ⊨ f.fst) : ssatisfied T f := by
  intro S hS hT
  obtain ⟨s⟩ := hS
  rw [realize_sentence_iff (fun _ => s)]
  apply H
  intro f' hf'
  rcases hf' with ⟨f'', hf'', rfl⟩
  rw [← realize_sentence_iff]
  exact hT hf''

/-! ## Model — bundled structure satisfying a sentence theory -/

namespace Model

variable {T : SentTheory L}

end Model

/-! ### Soundness at sentence level -/

lemma ssatisfied_soundness {T : SentTheory L} {A : sentence L} (H : T ⊢ₛ' A) :
    ssatisfied T A :=
  ssatisfied_of_satisfied (formula_soundness (Nonempty.some H))

/-! ### Sentence-level is_consistent -/

/-! ### Theory of a structure -/

/-! ### eliminates_quantifiers -/

/-! ### L_empty, T_empty, T_equality -/

/-! ## Section bd_alls (src/fol.lean lines 2706-2757) -/

end Fol
end Mod_Flypitch4_Fol

section Mod_Flypitch4_MeasureAlgebra
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Measure algebras as complete Boolean algebras.
-/

/-!
# Measure algebras

Given a finite measure `μ` on a measurable space `X`, the *measure algebra* of `μ` is the
Boolean algebra of measurable subsets of `X` modulo `μ`-null sets.  It is a classical fact
that this is a *complete* Boolean algebra: it is σ-complete (countable unions of measurable
sets are measurable), and it satisfies the countable chain condition (a family of pairwise
a.e.-disjoint sets of positive measure is countable, because a finite measure cannot contain
uncountably many disjoint sets of measure `> 1/n`), so that arbitrary suprema can be computed
as suprema of countable subfamilies of "essentially maximal measure".

This file constructs the measure algebra `MeasureAlgebra μ` and equips it with a
`NontrivialCompleteBooleanAlgebra` structure (the class used throughout Flypitch for
Boolean-valued models of set theory), and proves that it satisfies `CCC`.

The particular instance used to force `¬CH` is the *random algebra*: the measure algebra of the
product of `ℵ₂` copies of the fair-coin measure on Cantor space, see `RandomAlgebra.lean`.

## Main definitions

* `Flypitch.MeasureAlgebra μ` — measurable sets modulo `μ`-null sets.
* `Flypitch.MeasureAlgebra.mk μ s hs` — the class of a measurable set `s`.
* `Flypitch.MeasureAlgebra.meas` — the measure, descended to the measure algebra.

## Main results

* `Flypitch.MeasureAlgebra.instCompleteBooleanAlgebra` — the measure algebra of a finite measure
  is a complete Boolean algebra.
* `Flypitch.MeasureAlgebra.iSup_mk`, `Flypitch.MeasureAlgebra.iInf_mk` — countable suprema and
  infima are computed by unions and intersections.
* `Flypitch.MeasureAlgebra.CCC_measureAlgebra` — the measure algebra of a finite measure
  satisfies the countable chain condition.
-/

universe u

open MeasureTheory Filter Set Function
open scoped ENNReal Cardinal

namespace Flypitch

variable {X : Type u} [MeasurableSpace X]

/-- The type of measurable subsets of `X`. -/
abbrev MSet (X : Type u) [MeasurableSpace X] : Type u := {s : Set X // MeasurableSet s}

/-- Two measurable sets are equivalent if they differ by a `μ`-null set. -/
def aeSetoid (μ : Measure X) : Setoid (MSet X) where
  r s t := s.1 =ᵐ[μ] t.1
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The measure algebra of `μ`: measurable sets modulo `μ`-null sets. -/
def MeasureAlgebra (μ : Measure X) : Type u := Quotient (aeSetoid μ)

namespace MeasureAlgebra

variable {μ : Measure X}

/-- The class of a measurable set in the measure algebra. -/
def mk (μ : Measure X) (s : Set X) (hs : MeasurableSet s) : MeasureAlgebra μ :=
  Quotient.mk (aeSetoid μ) ⟨s, hs⟩

@[elab_as_elim]
protected lemma ind {p : MeasureAlgebra μ → Prop} (h : ∀ s hs, p (mk μ s hs))
    (a : MeasureAlgebra μ) : p a :=
  Quotient.ind (s := aeSetoid μ) (fun x => h x.1 x.2) a

lemma mk_eq_mk {s t : Set X} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    mk μ s hs = mk μ t ht ↔ s =ᵐ[μ] t :=
  Quotient.eq

lemma sound {s t : Set X} {hs : MeasurableSet s} {ht : MeasurableSet t} (h : s =ᵐ[μ] t) :
    mk μ s hs = mk μ t ht :=
  Quotient.sound h

/-- `s ≤ᵐ[μ] t` for sets, unfolded to a pointwise a.e. implication. -/
lemma ae_le_set_iff_ae_imp {s t : Set X} : s ≤ᵐ[μ] t ↔ ∀ᵐ x ∂μ, x ∈ s → x ∈ t := Iff.rfl

/-! ### The Boolean algebra structure

We first define the operations on the quotient, and then package them into a single
`BooleanAlgebra` instance (so that all order-theoretic instances on `MeasureAlgebra μ` derive
from one source).
-/

/-- The order on the measure algebra: a.e. inclusion. -/
protected def le' : MeasureAlgebra μ → MeasureAlgebra μ → Prop :=
  Quotient.lift₂ (s₁ := aeSetoid μ) (s₂ := aeSetoid μ) (fun s t => s.1 ≤ᵐ[μ] t.1)
    (fun s t s' t' hs ht => by
      have hs : s.1 =ᵐ[μ] s'.1 := hs
      have ht : t.1 =ᵐ[μ] t'.1 := ht
      exact propext ⟨fun h => hs.symm.le.trans (h.trans ht.le),
        fun h => hs.le.trans (h.trans ht.symm.le)⟩)

/-- Union on the measure algebra. -/
protected def sup' : MeasureAlgebra μ → MeasureAlgebra μ → MeasureAlgebra μ :=
  Quotient.map₂ (sa := aeSetoid μ) (sb := aeSetoid μ) (sc := aeSetoid μ)
    (fun s t => ⟨s.1 ∪ t.1, s.2.union t.2⟩) (fun s s' hs t t' ht => by
      have hs : s.1 =ᵐ[μ] s'.1 := hs
      have ht : t.1 =ᵐ[μ] t'.1 := ht
      exact (hs.union ht : (s.1 ∪ t.1 : Set X) =ᵐ[μ] (s'.1 ∪ t'.1 : Set X)))

/-- Intersection on the measure algebra. -/
protected def inf' : MeasureAlgebra μ → MeasureAlgebra μ → MeasureAlgebra μ :=
  Quotient.map₂ (sa := aeSetoid μ) (sb := aeSetoid μ) (sc := aeSetoid μ)
    (fun s t => ⟨s.1 ∩ t.1, s.2.inter t.2⟩) (fun s s' hs t t' ht => by
      have hs : s.1 =ᵐ[μ] s'.1 := hs
      have ht : t.1 =ᵐ[μ] t'.1 := ht
      exact (hs.inter ht : (s.1 ∩ t.1 : Set X) =ᵐ[μ] (s'.1 ∩ t'.1 : Set X)))

/-- Complement on the measure algebra. -/
protected def compl' : MeasureAlgebra μ → MeasureAlgebra μ :=
  Quotient.map (sa := aeSetoid μ) (sb := aeSetoid μ)
    (fun s => ⟨s.1ᶜ, s.2.compl⟩) (fun s s' hs => by
      have hs : s.1 =ᵐ[μ] s'.1 := hs
      exact (hs.compl : (s.1ᶜ : Set X) =ᵐ[μ] (s'.1ᶜ : Set X)))

private lemma le'_mk_mk {s t : Set X} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    MeasureAlgebra.le' (mk μ s hs) (mk μ t ht) ↔ s ≤ᵐ[μ] t := Iff.rfl

private lemma sup'_mk_mk {s t : Set X} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    MeasureAlgebra.sup' (mk μ s hs) (mk μ t ht) = mk μ (s ∪ t) (hs.union ht) := rfl

private lemma inf'_mk_mk {s t : Set X} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    MeasureAlgebra.inf' (mk μ s hs) (mk μ t ht) = mk μ (s ∩ t) (hs.inter ht) := rfl

private lemma compl'_mk {s : Set X} {hs : MeasurableSet s} :
    MeasureAlgebra.compl' (mk μ s hs) = mk μ sᶜ hs.compl := rfl

noncomputable instance instBooleanAlgebra : BooleanAlgebra (MeasureAlgebra μ) where
  le := MeasureAlgebra.le'
  sup := MeasureAlgebra.sup'
  inf := MeasureAlgebra.inf'
  compl := MeasureAlgebra.compl'
  top := mk μ univ MeasurableSet.univ
  bot := mk μ ∅ MeasurableSet.empty
  sdiff a b := MeasureAlgebra.inf' a (MeasureAlgebra.compl' b)
  himp a b := MeasureAlgebra.sup' b (MeasureAlgebra.compl' a)
  le_refl a := by
    induction a using MeasureAlgebra.ind with
    | h s hs => exact EventuallyLE.rfl
  le_trans a b c hab hbc := by
    induction a using MeasureAlgebra.ind with
    | h s hs => induction b using MeasureAlgebra.ind with
      | h t ht => induction c using MeasureAlgebra.ind with
        | h u hu => exact (le'_mk_mk.mp hab).trans (le'_mk_mk.mp hbc)
  le_antisymm a b hab hba := by
    induction a using MeasureAlgebra.ind with
    | h s hs => induction b using MeasureAlgebra.ind with
      | h t ht => exact sound ((le'_mk_mk.mp hab).antisymm (le'_mk_mk.mp hba))
  le_sup_left a b := by
    induction a using MeasureAlgebra.ind with
    | h s hs => induction b using MeasureAlgebra.ind with
      | h t ht =>
        rw [sup'_mk_mk, le'_mk_mk]
        exact (subset_union_left (s := s) (t := t)).eventuallyLE
  le_sup_right a b := by
    induction a using MeasureAlgebra.ind with
    | h s hs => induction b using MeasureAlgebra.ind with
      | h t ht =>
        rw [sup'_mk_mk, le'_mk_mk]
        exact (subset_union_right (s := s) (t := t)).eventuallyLE
  sup_le a b c hac hbc := by
    induction a using MeasureAlgebra.ind with
    | h s hs => induction b using MeasureAlgebra.ind with
      | h t ht => induction c using MeasureAlgebra.ind with
        | h u hu =>
          rw [sup'_mk_mk, le'_mk_mk, ae_le_set_iff_ae_imp]
          rw [le'_mk_mk, ae_le_set_iff_ae_imp] at hac hbc
          filter_upwards [hac, hbc] with x hx₁ hx₂
          rintro (hx | hx)
          · exact hx₁ hx
          · exact hx₂ hx
  inf_le_left a b := by
    induction a using MeasureAlgebra.ind with
    | h s hs => induction b using MeasureAlgebra.ind with
      | h t ht =>
        rw [inf'_mk_mk, le'_mk_mk]
        exact (inter_subset_left (s := s) (t := t)).eventuallyLE
  inf_le_right a b := by
    induction a using MeasureAlgebra.ind with
    | h s hs => induction b using MeasureAlgebra.ind with
      | h t ht =>
        rw [inf'_mk_mk, le'_mk_mk]
        exact (inter_subset_right (s := s) (t := t)).eventuallyLE
  le_inf a b c hab hac := by
    induction a using MeasureAlgebra.ind with
    | h s hs => induction b using MeasureAlgebra.ind with
      | h t ht => induction c using MeasureAlgebra.ind with
        | h u hu =>
          rw [inf'_mk_mk, le'_mk_mk, ae_le_set_iff_ae_imp]
          rw [le'_mk_mk, ae_le_set_iff_ae_imp] at hab hac
          filter_upwards [hab, hac] with x hx₁ hx₂
          exact fun hx => ⟨hx₁ hx, hx₂ hx⟩
  le_sup_inf a b c := by
    induction a using MeasureAlgebra.ind with
    | h s hs => induction b using MeasureAlgebra.ind with
      | h t ht => induction c using MeasureAlgebra.ind with
        | h u hu =>
          show MeasureAlgebra.le' (MeasureAlgebra.inf' (MeasureAlgebra.sup' (mk μ s hs) (mk μ t ht))
            (MeasureAlgebra.sup' (mk μ s hs) (mk μ u hu)))
            (MeasureAlgebra.sup' (mk μ s hs) (MeasureAlgebra.inf' (mk μ t ht) (mk μ u hu)))
          rw [sup'_mk_mk, sup'_mk_mk, inf'_mk_mk, inf'_mk_mk, sup'_mk_mk, le'_mk_mk,
            ae_le_set_iff_ae_imp]
          exact Eventually.of_forall fun x hx => by
            simp only [mem_inter_iff, mem_union] at hx ⊢
            tauto
  inf_compl_le_bot a := by
    induction a using MeasureAlgebra.ind with
    | h s hs =>
      show MeasureAlgebra.le' (MeasureAlgebra.inf' (mk μ s hs) (MeasureAlgebra.compl' (mk μ s hs)))
        (mk μ ∅ MeasurableSet.empty)
      rw [compl'_mk, inf'_mk_mk, le'_mk_mk, ae_le_set_iff_ae_imp]
      exact Eventually.of_forall fun x hx => (hx.2 hx.1).elim
  top_le_sup_compl a := by
    induction a using MeasureAlgebra.ind with
    | h s hs =>
      show MeasureAlgebra.le' (mk μ univ MeasurableSet.univ)
        (MeasureAlgebra.sup' (mk μ s hs) (MeasureAlgebra.compl' (mk μ s hs)))
      rw [compl'_mk, sup'_mk_mk, le'_mk_mk, ae_le_set_iff_ae_imp]
      exact Eventually.of_forall fun x _ => by
        simp only [mem_union, mem_compl_iff]; tauto
  le_top a := by
    induction a using MeasureAlgebra.ind with
    | h s hs =>
      show MeasureAlgebra.le' (mk μ s hs) (mk μ univ MeasurableSet.univ)
      exact (subset_univ s).eventuallyLE
  bot_le a := by
    induction a using MeasureAlgebra.ind with
    | h s hs =>
      show MeasureAlgebra.le' (mk μ ∅ MeasurableSet.empty) (mk μ s hs)
      exact (empty_subset s).eventuallyLE
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

lemma mk_le_mk {s t : Set X} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    mk μ s hs ≤ mk μ t ht ↔ s ≤ᵐ[μ] t :=
  Iff.rfl

lemma bot_def : (⊥ : MeasureAlgebra μ) = mk μ ∅ MeasurableSet.empty := rfl

/-! ### The measure on the measure algebra -/

/-- The measure `μ`, descended to the measure algebra. -/
noncomputable def meas (μ : Measure X) : MeasureAlgebra μ → ℝ≥0∞ :=
  Quotient.lift (s := aeSetoid μ) (fun s => μ s.1) (fun _ _ h => measure_congr h)

@[simp] lemma meas_mk {s : Set X} {hs : MeasurableSet s} : meas μ (mk μ s hs) = μ s := rfl

lemma meas_eq_zero_iff {a : MeasureAlgebra μ} : meas μ a = 0 ↔ a = ⊥ := by
  induction a using MeasureAlgebra.ind with
  | h s hs => rw [meas_mk, bot_def, mk_eq_mk, ae_eq_empty]

lemma bot_lt_iff_meas_pos {a : MeasureAlgebra μ} : ⊥ < a ↔ 0 < meas μ a := by
  rw [bot_lt_iff_ne_bot, pos_iff_ne_zero, Ne, Ne, meas_eq_zero_iff]

lemma meas_top : meas μ (⊤ : MeasureAlgebra μ) = μ univ := rfl

/-! ### The countable chain condition -/

/-! ### Completeness

For a set `S` of classes, we choose a countable family `T` of representatives of members of `S`
whose union has the largest possible measure; then every member of `S` is a.e. contained in
`⋃ T`, and `⋃ T` is a least upper bound of `S`.
-/

section complete

/-- The measurable representatives of the members of a set of classes. -/
def reps (S : Set (MeasureAlgebra μ)) : Set (MSet X) := {s | mk μ s.1 s.2 ∈ S}

/-- The union of a family of measurable sets. -/
def sUnion' (T : Set (MSet X)) : Set X := ⋃ t ∈ T, t.1

lemma measurableSet_sUnion' {T : Set (MSet X)} (hT : T.Countable) :
    MeasurableSet (sUnion' T) :=
  MeasurableSet.biUnion hT (fun t _ => t.2)

lemma sUnion'_mono {T T' : Set (MSet X)} (h : T ⊆ T') : sUnion' T ⊆ sUnion' T' :=
  biUnion_subset_biUnion_left h

lemma sUnion'_insert (t : MSet X) (T : Set (MSet X)) :
    sUnion' (insert t T) = t.1 ∪ sUnion' T :=
  biUnion_insert t T (fun t : MSet X => t.1)

/-- If every member of a countable family `T` is a.e. below `u`, so is `⋃ T`. -/
lemma sUnion'_ae_le {T : Set (MSet X)} (hT : T.Countable) {u : Set X}
    (h : ∀ t ∈ T, t.1 ≤ᵐ[μ] u) : sUnion' T ≤ᵐ[μ] u := by
  rw [ae_le_set]
  have : sUnion' T \ u = ⋃ t ∈ T, (t.1 \ u) := by
    simp only [sUnion', iUnion_diff]
  rw [this, measure_biUnion_null_iff hT]
  intro t ht
  exact ae_le_set.mp (h t ht)

variable [IsFiniteMeasure μ]

/-- The key lemma: for every set `S` of classes there is a countable family `T` of
representatives of members of `S` such that every member of `S` is a.e. contained in `⋃ T`. -/
theorem exists_countable_essUnion (S : Set (MeasureAlgebra μ)) :
    ∃ T : Set (MSet X), T ⊆ reps S ∧ T.Countable ∧
      ∀ s ∈ reps S, s.1 ≤ᵐ[μ] sUnion' T := by
  classical
  -- the countable subfamilies of `reps S`
  let 𝒞 : Set (Set (MSet X)) := {T | T ⊆ reps S ∧ T.Countable}
  -- the supremum of the measures of their unions
  let m : ℝ≥0∞ := ⨆ T : 𝒞, μ (sUnion' T.1)
  have hm_le : ∀ T ∈ 𝒞, μ (sUnion' T) ≤ m := fun T hT =>
    le_iSup (fun T : 𝒞 => μ (sUnion' T.1)) ⟨T, hT⟩
  -- for every rational `q < m` choose a countable subfamily whose union has measure `> q`
  have hq : ∀ q : ℚ, ∃ T ∈ 𝒞, ((Real.toNNReal q : ℝ≥0∞) < m → (Real.toNNReal q : ℝ≥0∞) <
      μ (sUnion' T)) := by
    intro q
    by_cases hqm : (Real.toNNReal q : ℝ≥0∞) < m
    · obtain ⟨⟨T, hT⟩, hTq⟩ := lt_iSup_iff.mp hqm
      exact ⟨T, hT, fun _ => hTq⟩
    · exact ⟨∅, ⟨empty_subset _, countable_empty⟩, fun h => (hqm h).elim⟩
  choose T hT𝒞 hTq using hq
  -- `U := ⋃ q, T q` is again a countable subfamily
  let U : Set (MSet X) := ⋃ q, T q
  have hU_sub : U ⊆ reps S := iUnion_subset fun q => (hT𝒞 q).1
  have hU_count : U.Countable := countable_iUnion fun q => (hT𝒞 q).2
  have hU𝒞 : U ∈ 𝒞 := ⟨hU_sub, hU_count⟩
  have hU_meas : MeasurableSet (sUnion' U) := measurableSet_sUnion' hU_count
  -- its union has measure exactly `m`
  have hUm : μ (sUnion' U) = m := by
    refine le_antisymm (hm_le U hU𝒞) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, -, hq₁, hq₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    have h₁ := hTq q hq₂
    have h₂ : μ (sUnion' (T q)) ≤ μ (sUnion' U) :=
      measure_mono (sUnion'_mono (subset_iUnion T q))
    exact absurd (h₁.trans_le h₂) (not_lt.mpr hq₁.le)
  refine ⟨U, hU_sub, hU_count, ?_⟩
  -- every representative is a.e. contained in `⋃ U`: otherwise adding it would increase the
  -- measure beyond `m`
  intro s hs
  rw [ae_le_set]
  by_contra hpos
  have hpos : 0 < μ (s.1 \ sUnion' U) := pos_iff_ne_zero.mpr hpos
  have hU'𝒞 : insert s U ∈ 𝒞 := ⟨insert_subset hs hU_sub, hU_count.insert s⟩
  have h_eq : μ (sUnion' (insert s U)) = μ (sUnion' U) + μ (s.1 \ sUnion' U) := by
    rw [sUnion'_insert, union_comm, ← union_diff_self,
      measure_union disjoint_sdiff_right (s.2.diff hU_meas)]
  have h_lt : μ (sUnion' U) < μ (sUnion' (insert s U)) := by
    rw [h_eq]
    exact ENNReal.lt_add_right (measure_ne_top μ _) hpos.ne'
  exact absurd (hm_le _ hU'𝒞) (not_le.mpr (hUm ▸ h_lt))

/-- A countable family of representatives of `S` whose union is an essential union of `S`. -/
noncomputable def essFamily (S : Set (MeasureAlgebra μ)) : Set (MSet X) :=
  Classical.choose (exists_countable_essUnion S)

lemma essFamily_subset (S : Set (MeasureAlgebra μ)) : essFamily S ⊆ reps S :=
  (Classical.choose_spec (exists_countable_essUnion S)).1

lemma essFamily_countable (S : Set (MeasureAlgebra μ)) : (essFamily S).Countable :=
  (Classical.choose_spec (exists_countable_essUnion S)).2.1

lemma ae_le_sUnion'_essFamily (S : Set (MeasureAlgebra μ)) {s : MSet X} (hs : s ∈ reps S) :
    s.1 ≤ᵐ[μ] sUnion' (essFamily S) :=
  (Classical.choose_spec (exists_countable_essUnion S)).2.2 s hs

/-- The essential union of a set of classes: the supremum in the measure algebra. -/
noncomputable def sSup' (S : Set (MeasureAlgebra μ)) : MeasureAlgebra μ :=
  mk μ (sUnion' (essFamily S)) (measurableSet_sUnion' (essFamily_countable S))

theorem isLUB_sSup' (S : Set (MeasureAlgebra μ)) : IsLUB S (sSup' S) := by
  constructor
  · intro a ha
    induction a using MeasureAlgebra.ind with
    | h s hs => exact mk_le_mk.mpr (ae_le_sUnion'_essFamily S (s := ⟨s, hs⟩) ha)
  · intro b hb
    induction b using MeasureAlgebra.ind with
    | h u hu =>
      apply mk_le_mk.mpr
      apply sUnion'_ae_le (essFamily_countable S)
      intro t ht
      exact mk_le_mk.mp (hb (essFamily_subset S ht))

/-- The infimum, defined via complements. -/
noncomputable def sInf' (S : Set (MeasureAlgebra μ)) : MeasureAlgebra μ :=
  (sSup' ((·ᶜ) '' S))ᶜ

theorem isGLB_sInf' (S : Set (MeasureAlgebra μ)) : IsGLB S (sInf' S) := by
  have h := isLUB_sSup' ((·ᶜ) '' S)
  constructor
  · intro a ha
    exact compl_le_of_compl_le (h.1 (mem_image_of_mem _ ha))
  · intro b hb
    apply le_compl_of_le_compl
    apply h.2
    rintro _ ⟨a, ha, rfl⟩
    exact compl_le_compl (hb ha)

noncomputable instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (MeasureAlgebra μ) where
  __ := instBooleanAlgebra (μ := μ)
  sSup := sSup'
  isLUB_sSup := isLUB_sSup'
  sInf := sInf'
  isGLB_sInf := isGLB_sInf'

/-- The measure algebra of a probability measure is a nontrivial complete Boolean algebra. -/
noncomputable instance instNontrivialCompleteBooleanAlgebra [IsProbabilityMeasure μ] :
    NontrivialCompleteBooleanAlgebra (MeasureAlgebra μ) where
  __ := instCompleteBooleanAlgebra (μ := μ)
  bot_lt_top := by
    rw [bot_lt_iff_meas_pos, meas_top, measure_univ]
    exact zero_lt_one

end complete

end MeasureAlgebra

end Flypitch
end Mod_Flypitch4_MeasureAlgebra


