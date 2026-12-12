-- Prove2me | solution 1 for MindUploadingTheory.maximal_policy_preserves_learning_histories
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:30:32.935864+00:00
-- url     : https://prove2.me/submissions/d9118e2c-86dc-4900-902f-66dc1a910676

import Definitions.hex_43.hex_a0.Def_MUT_MaximalFaithfulUpdates

open MindUploadingTheory

theorem solution {B V A O : Type}
    (G : (B × V) → A → B × V) (observe : (B × V) → A → O)
    (K : Set V) (legitimate : (B × V) → A → Prop)
    (hcompat : ∀ state action, state.2 ∈ K → legitimate state action →
      ∀ other otherAction, other.2 ∈ K →
        observe other otherAction = observe state action →
        (G other otherAction).2 ∈ K)
    (state : B × V) (hstate : state.2 ∈ K) :
    (∀ actions,
      (mutGuardedValueRun G observe (mutSafeAudit G observe K) state actions).2 ∈ K) ∧
    (∀ actions, MUTLegitimateHistory G legitimate state actions →
      mutGuardedValueRun G observe (mutSafeAudit G observe K) state actions =
        actions.foldl G state) := by
  let permit := mutSafeAudit G observe K
  have stable (s : B × V) (a : A) (hk : s.2 ∈ K) :
      (mutGuardedValueUpdate G observe permit s a).2 ∈ K := by
    unfold mutGuardedValueUpdate
    split
    · next h => exact h s a hk rfl
    · exact hk
  constructor
  · intro actions
    induction actions generalizing state with
    | nil => exact hstate
    | cons action actions ih =>
      exact ih _ (stable state action hstate)
  · intro actions
    induction actions generalizing state with
    | nil => intro _; rfl
    | cons a actions ih =>
      intro h
      rw [MUTLegitimateHistory] at h
      have ha : observe state a ∈ permit := hcompat state a hstate h.1
      have hstep : mutGuardedValueUpdate G observe permit state a = G state a := by
        unfold mutGuardedValueUpdate
        exact if_pos ha
      change mutGuardedValueRun G observe permit
        (mutGuardedValueUpdate G observe permit state a) actions = actions.foldl G (G state a)
      rw [hstep]
      exact ih (G state a) (ha state a hstate rfl) h.2
