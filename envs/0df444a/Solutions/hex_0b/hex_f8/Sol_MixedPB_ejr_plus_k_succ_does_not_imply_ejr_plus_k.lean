-- Prove2me | solution 1 for MixedPB.ejr_plus_k_succ_does_not_imply_ejr_plus_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:35:52.210513+00:00
-- url     : https://prove2.me/submissions/6afb5e58-3cbb-4709-bcca-a53ec6838a4e

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK

set_option autoImplicit false

namespace MixedPB
namespace EJRPlusKStrict

/-- One voter, `k+1` unit-cost projects all approved, budget `k + 1/2`. -/
noncomputable def I0 (k : ℕ) : Instance 1 (Fin (k + 1)) where
  budget := k + 1 / 2
  approvals := fun _ => Finset.univ
  cost := fun _ => 1
  n_pos := by norm_num
  budget_pos := by positivity
  cost_pos := by intro p; norm_num
  support_nonempty := by intro p; exact ⟨0, by simp⟩

lemma costSet_eq (k : ℕ) (T : Finset (Fin (k + 1))) : costSet (I0 k) T = T.card := by
  simp [costSet, I0]

end EJRPlusKStrict
end MixedPB

open MixedPB MixedPB.EJRPlusKStrict in
theorem solution (k : ℕ) :
    ∃ (I : Instance 1 (Fin (k + 1))) (Pstar : Finset (Fin (k + 1))),
      EJRPlusK I 1 (k + 1) Pstar ∧ ¬ EJRPlusK I 1 k Pstar := by
  refine ⟨I0 k, ∅, ?_, ?_⟩
  · intro N' hne Q _ hQ
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, hi, ?_⟩
    have hcard : (N'.card : ℝ) ≤ 1 := by
      have := Finset.card_le_univ N'
      simp at this
      exact_mod_cast this
    rw [costSet_eq, hQ]
    simp [costSatisfaction, costSet, I0]
    have h0 : (0 : ℝ) ≤ k + 1 / 2 := by positivity
    nlinarith
  · intro h
    set Q : Finset (Fin (k + 1)) := Finset.univ.filter (fun p => p.val < k) with hQdef
    have hQcard : Q.card = k := by
      rw [hQdef, Fin.card_filter_val_lt]; omega
    obtain ⟨i, -, hlt⟩ := h {0} (by simp) Q
      (by intro q _; simp [commonApproved, I0]) hQcard
    rw [costSet_eq, hQcard] at hlt
    simp [costSatisfaction, costSet, I0] at hlt
    linarith
