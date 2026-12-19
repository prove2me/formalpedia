-- Prove2me | solution 1 for MixedPB.multiwinner_mes_feasible_and_welfare_le_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:56:28.816837+00:00
-- url     : https://prove2.me/submissions/58736e2c-4012-4406-a604-76c419982b3b

import Theorems.hex_9e.hex_52.Thm_MixedPB_mes_run_cost_equals_spending
import Theorems.hex_4d.hex_e2.Thm_MixedPB_multiwinner_greedy_efficient

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (v : GreedyVariant)
    (T : Finset P) (hT : GreedyRun I I.budget v ∅ T)
    (μ : P → ℝ) (Q : Finset P) (hQ : IsMESOutcome I μ ∅ (fun _ => I.budget / n) Q) :
    costSet I Q ≤ I.budget ∧ welfare I Q ≤ welfare I T := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hb : ∀ i : Fin n, (0 : ℝ) ≤ I.budget / n := fun _ => div_nonneg I.budget_pos.le hn.le
  have hc := (mes_run_cost_equals_spending I μ).2 ∅ _ Q hb hQ
  have hsum : ∑ _i : Fin n, I.budget / n = I.budget := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hfeas : costSet I Q ≤ I.budget := by
    rw [hsum] at hc; simpa [costSet] using hc
  exact ⟨hfeas, multiwinner_greedy_efficient I hI v I.budget T hT Q hfeas⟩
