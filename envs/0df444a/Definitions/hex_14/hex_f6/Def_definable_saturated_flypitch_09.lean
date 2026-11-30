-- Prove2me | Definitions.hex_14.hex_f6.Def_definable_saturated_flypitch_09
-- name    : definable_saturated_flypitch_09
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:52:51.482968+00:00
-- url     : https://prove2.me/theorems/14f6f23b-1c5d-5b0a-a6c0-a7a10aae7b65
-- title:
--   Definable saturated arithmetic: Flypitch4 Boolean-valued forcing supplement (09)
-- statement:
--   Supplementary Boolean-valued set theory and forcing lemmas from `Flypitch4` (not already present in `Def_CH_Cohen_Library01`–`10`) required for the relative consistency of CH with a parameter-free definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   This bundle extends `Def_CH_Cohen_Library10` with declarations from: Flypitch4.Completeness.
--
--   **Formalization Note.** Ported under Apache-2.0 from Jesse Han and Floris van Doorn's Flypitch, Ian Klatzco's Lean 4 port, and Elliot Glazer's `erdos501` (`218d1c1e46f77d4db80e566d1721782e85b94a17`).
-- source:
--   https://github.com/elliotglazer/erdos501/tree/218d1c1e46f77d4db80e566d1721782e85b94a17/Flypitch4

import Definitions.hex_57.hex_c8.Def_CH_Cohen_Library10
import Definitions.hex_04.hex_0b.Def_definable_saturated_flypitch_08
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

section Mod_Flypitch4_Completeness
set_option autoImplicit true
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2019 The Flypitch Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Jesse Han, Floris van Doorn
Lean 4 port: Ian Klatzco, Claude
-/
-- Lean 4 port of src/completeness.lean (59 lines) — Task 20


namespace Fol

open Lhom

universe u

variable {L : Language.{u}}

/-!
## satisfied_of_provable
Soundness: provability implies semantic consequence.
-/

lemma satisfied_of_provable (T : SentTheory L) (ψ : sentence L) (h : T ⊢ₛ' ψ) :
    ssatisfied T ψ :=
  ssatisfied_soundness h

/-!
## completeness_for_inconsistent_theories
For an inconsistent theory, provability and semantic entailment coincide trivially.
-/

/-!
## model_existence
T is consistent iff there is a nonempty model of T.
-/

theorem model_existence (T : SentTheory L) :
    T.is_consistent ↔ ∃ M : Structure L, Nonempty M.carrier ∧ all_realize_sentence M T := by
  constructor
  · intro hT
    -- Build the term model of the complete henkinization, then reduct back to L
    let M' := term_model (completion_of_henkinization_complete hT)
                         (completion_of_henkinization_is_henkin hT)
    let M : Structure L := Lhom.reduct (henkin_language_canonical_map 0) M'
    refine ⟨M, ?_, ?_⟩
    · -- nonemptiness: term_model' T = Quotient (closed_term L) (term_setoid T) is nonempty
      -- We get a constant from has_enough_constants: use bd_const c as a witness
      rw [show M.carrier = M'.carrier from Lhom.reduct_coe M']
      show Nonempty (term_model' (completion_of_henkinization hT))
      obtain ⟨C, _⟩ := completion_of_henkinization_is_henkin hT
      exact ⟨@Quotient.mk'' _ (term_setoid _) (bd_const (C bd_falsum))⟩
    · -- T satisfaction
      exact reduct_of_complete_henkinization_models_T hT
  · intro h_ex
    -- A model of T yields consistency: any proof of ⊥ from T would be unsound
    obtain ⟨M, H_nonempty, H_sat⟩ := h_ex
    intro h_prov
    have : ssatisfied T (bd_falsum : sentence L) := ssatisfied_soundness h_prov
    exact (this H_nonempty H_sat).elim

/-!
## nonempty_model_of_consis
A consistent theory has a nonempty model.
-/

noncomputable def nonempty_model_of_consis {T : SentTheory L} (hT : T.is_consistent) :
    Σ' M : Structure L, Nonempty M.carrier ∧ all_realize_sentence M T := by
  have := (model_existence T).mp hT
  exact ⟨this.choose, this.choose_spec.1, this.choose_spec.2⟩

/-!
## completeness
The Gödel completeness theorem: T ⊢ₛ' ψ ↔ ssatisfied T ψ.
-/

theorem completeness (T : SentTheory L) (ψ : sentence L) : (T ⊢ₛ' ψ) ↔ ssatisfied T ψ := by
  constructor
  · exact satisfied_of_provable T ψ
  · intro H
    -- If ψ is not provable, then insert (bd_not ψ) T is consistent
    by_contra h_not_prov
    have h_consis : (insert (bd_not ψ) T).is_consistent :=
      consis_not_of_not_provable h_not_prov
    -- Get a nonempty model of insert (bd_not ψ) T
    obtain ⟨M, H_nonempty, H_sat⟩ := nonempty_model_of_consis h_consis
    -- M satisfies T (as a subset)
    have H_T : all_realize_sentence M T :=
      all_realize_sentence_of_subset H_sat (Set.subset_insert _ _)
    -- M satisfies ψ (from the semantic entailment hypothesis)
    have H_ψ : M ⊨ₘ ψ := H H_nonempty H_T
    -- M satisfies bd_not ψ
    have H_nψ : M ⊨ₘ (bd_not ψ : sentence L) :=
      H_sat (Set.mem_insert _ _)
    -- Contradiction: ψ and ¬ψ both hold
    simp only [realize_sentence_not] at H_nψ
    exact H_nψ H_ψ

/-!
## compactness
Semantic compactness: T ⊨ f iff some finite subset of T semantically entails f.
-/

end Fol
end Mod_Flypitch4_Completeness


