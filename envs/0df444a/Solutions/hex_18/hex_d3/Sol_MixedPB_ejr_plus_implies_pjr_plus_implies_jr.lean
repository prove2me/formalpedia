-- Prove2me | solution 1 for MixedPB.ejr_plus_implies_pjr_plus_implies_jr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:52:05.120654+00:00
-- url     : https://prove2.me/submissions/4a9a1ab0-97de-4026-b526-e2a676766522

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Q : Finset P) :
    (EJRPlus I α Q →
      ∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        α * (N'.card : ℝ) * I.budget / (n : ℝ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) ∧
    ((∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        α * (N'.card : ℝ) * I.budget / (n : ℝ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) →
      ∀ N' : Finset (Fin n), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
        ∀ p ∈ commonApproved I N' \ Q, α * (N'.card : ℝ) * I.budget / (n : ℝ) < I.cost p) := by
  refine ⟨fun h N' hN' p hp => ?_, fun h N' hN' hunrep p hp => ?_⟩
  · obtain ⟨i, hi, hlt⟩ := h N' hN' p hp
    have hsub : Q ∩ I.approvals i ⊆ Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i := by
      intro q hq
      rw [Finset.mem_inter] at hq
      exact Finset.mem_filter.mpr ⟨hq.1, i, hi, hq.2⟩
    have hle : costSatisfaction I i Q ≤ costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => (I.cost_pos q).le
    linarith
  · have h1 := h N' hN' p hp
    have hemp : (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hq ⟨i, hi, hqi⟩
      have : q ∈ I.approvals i ∩ Q := Finset.mem_inter.mpr ⟨hqi, hq⟩
      rw [hunrep i hi] at this
      exact Finset.notMem_empty _ this
    rw [hemp] at h1
    simpa [costSet] using h1
