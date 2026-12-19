-- Prove2me | solution 1 for ChoresWMMS.ELB.total_recipient_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:07:07.751315+00:00
-- url     : https://prove2.me/submissions/4ebfaea2-1c94-4ce6-b38b-55d6eaf1cb31

import Theorems.hex_57.hex_cb.Thm_ChoresWMMS_ELB_forbidden_edges

open Finset ChoresWMMS ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) (α : ℝ) (hα : α < q t)
    (A : Node K → Node K) (hA : IsApproxWMMS (inst t K) α A) :
    ∑ x : Node K, (inst t K).cost x (bundle A x) = K := by
  -- each chore costs its recipient exactly its price 1/2^b
  have hprice : ∀ h : Node K, (inst t K).v (A h) h = 1 / 2 ^ (h.1 : ℕ) := by
    intro h
    show cost (A h) h = _
    unfold cost
    by_cases h0 : ((A h).1 : ℕ) = 0
    · rw [h0, max_eq_right (Nat.zero_le _)]
    · have := forbidden_edges t ht K hK α hα A hA h h0
      rw [max_eq_right this.le]
  have hswap : ∑ x : Node K, (inst t K).cost x (bundle A x) = ∑ h : Node K, (inst t K).v (A h) h := by
    unfold Instance.cost bundle
    rw [← Finset.sum_fiberwise (s := univ) (g := A) (f := fun h => (inst t K).v (A h) h)]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun h hh => ?_))
    rw [(mem_filter.mp hh).2]
  rw [hswap, Fintype.sum_congr _ _ hprice, Fintype.sum_sigma]
  have : ∀ a : Fin K, (∑ p : Fin (2 ^ (a : ℕ)), (1 : ℝ) / 2 ^ (((⟨a, p⟩ : Node K)).1 : ℕ)) = 1 := by
    intro a
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [Fintype.sum_congr _ _ this]
  simp
