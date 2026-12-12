-- Prove2me | solution 1 for MindUploadingTheory.maximal_faithful_update_boundary
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:29:14.746775+00:00
-- url     : https://prove2.me/submissions/346772ae-9e48-466e-9823-0a1a62680bcc

import Definitions.hex_43.hex_a0.Def_MUT_MaximalFaithfulUpdates

open MindUploadingTheory

theorem solution {B V A O : Type}
    (G : (B × V) → A → B × V) (observe : (B × V) → A → O)
    (K : Set V) (legitimate : (B × V) → A → Prop)
    (hnonempty : ∃ state action, state.2 ∈ K ∧ legitimate state action) :
    ((∃ permit : Set O,
      MUTUpdateSafe G observe K permit ∧
      MUTUpdateFaithful observe K legitimate permit) ↔
      (∀ state action, state.2 ∈ K → legitimate state action →
        ∀ other otherAction, other.2 ∈ K →
          observe other otherAction = observe state action →
          (G other otherAction).2 ∈ K)) ∧
    ((∀ state action, state.2 ∈ K → legitimate state action →
        ∀ other otherAction, other.2 ∈ K →
          observe other otherAction = observe state action →
          (G other otherAction).2 ∈ K) →
      MUTUpdateSafe G observe K (mutSafeAudit G observe K) ∧
      MUTUpdateFaithful observe K legitimate (mutSafeAudit G observe K) ∧
      (∀ permit, MUTUpdateSafe G observe K permit →
        permit ⊆ mutSafeAudit G observe K) ∧
      (∀ state action, state.2 ∈ K → legitimate state action →
        mutGuardedValueUpdate G observe (mutSafeAudit G observe K) state action =
          G state action)) := by
  have hs : MUTUpdateSafe G observe K (mutSafeAudit G observe K) := by
    intro s a hk ho
    exact ho s a hk rfl
  have hm (permit : Set O) (h : MUTUpdateSafe G observe K permit) :
      permit ⊆ mutSafeAudit G observe K := by
    intro o ho s a hk heq
    apply h s a hk
    rw [heq]
    exact ho
  constructor
  · constructor
    · rintro ⟨permit, hsafe, hfaith⟩ s a hk hl
      exact hm permit hsafe (hfaith s a hk hl)
    · intro hcompat
      exact ⟨mutSafeAudit G observe K, hs, hcompat⟩
  · intro hcompat
    refine ⟨hs, hcompat, hm, ?_⟩
    intro s a hk hl
    have hmem : observe s a ∈ mutSafeAudit G observe K := hcompat s a hk hl
    exact if_pos hmem
