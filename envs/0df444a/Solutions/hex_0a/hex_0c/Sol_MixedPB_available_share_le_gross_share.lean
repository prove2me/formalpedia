-- Prove2me | solution 1 for MixedPB.available_share_le_gross_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:54:59.58512+00:00
-- url     : https://prove2.me/submissions/ecbaed97-5aaa-4323-a9ab-373356f74765

import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_k α : ℝ) (pre : Finset P) (h : AvailableShare I B_k pre α) :
    α ≤ B_k / I.budget ∧ (α = B_k / I.budget ↔ pre = ∅) := by
  have hB := I.budget_pos
  have hc0 : 0 ≤ costSet I pre := Finset.sum_nonneg fun p _ => (I.cost_pos p).le
  have hpos : pre.Nonempty → 0 < costSet I pre := fun hne =>
    Finset.sum_pos (fun p _ => I.cost_pos p) hne
  unfold AvailableShare at h
  subst h
  refine ⟨div_le_div_of_nonneg_right (by linarith) hB.le, ⟨fun heq => ?_, fun he => ?_⟩⟩
  · by_contra hne
    have := hpos (Finset.nonempty_iff_ne_empty.2 hne)
    have h2 : (B_k - costSet I pre) / I.budget < B_k / I.budget :=
      div_lt_div_of_pos_right (by linarith) hB
    linarith
  · subst he; simp [costSet]
