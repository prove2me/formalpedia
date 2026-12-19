-- Prove2me | solution 1 for ChoresWMMS.lemma_2_g1_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:42:59.260735+00:00
-- url     : https://prove2.me/submissions/80ac4def-0947-4883-88db-f5fa9e32471b

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace G1T

open Finset T4

theorem sum_items {β : Type} [AddCommMonoid β] {k : ℕ} (F : T4Item k → β) :
    ∑ x, F x = F (Sum.inl ()) + ∑ g : Fin (k - 1),
      ((∑ p : Fin ((2 ^ k) ^ (g.val + 1) / 2), F (Sum.inr ⟨g, Sum.inl p⟩)) +
        ∑ q : Fin ((2 ^ k) ^ (g.val + 1)), F (Sum.inr ⟨g, Sum.inr q⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [Fintype.sum_sum_type]

theorem cost1_p (k : ℕ) (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)) :
    cost k 1 (Sum.inr ⟨g, Sum.inl p⟩) = weight k (g.val + 2) := by
  simp [cost, show ¬ g.val + 2 < 1 by omega, show g.val + 2 ≠ 1 by omega]

theorem cost1_q (k : ℕ) (g : Fin (k - 1)) (q : Fin ((2 ^ k) ^ (g.val + 1))) :
    cost k 1 (Sum.inr ⟨g, Sum.inr q⟩) = weight k (g.val + 2) / 2 := by
  simp [cost, show ¬ g.val + 2 < 1 by omega, show g.val + 2 ≠ 1 by omega]

theorem half_cast (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (((2 ^ k) ^ m / 2 : ℕ) : ℝ) = ((2 : ℝ) ^ k) ^ m / 2 := by
  have h2 : 2 ∣ (2 ^ k) ^ m := by
    apply dvd_pow _ (by omega)
    exact dvd_pow_self 2 (by omega)
  rw [Nat.cast_div h2 (by norm_num)]
  push_cast; ring

theorem block_val (k : ℕ) (hk : 1 ≤ k) (g : ℕ) :
    (((2 ^ k) ^ (g + 1) / 2 : ℕ) : ℝ) * weight k (g + 2) +
      (((2 ^ k) ^ (g + 1) : ℕ) : ℝ) * (weight k (g + 2) / 2) = 2 ^ g := by
  rw [half_cast k (g + 1) hk (by omega)]
  simp only [weight, show g + 2 ≠ 1 by omega, if_false, show g + 2 - 2 = g by omega,
    show g + 2 - 1 = g + 1 by omega]
  have : ((2 : ℝ) ^ k) ^ (g + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem items_total (k : ℕ) (hk : 1 ≤ k) :
    ∑ x : T4Item k, cost k 1 x = 2 ^ (k - 1) := by
  rw [sum_items]
  have hb : ∀ g : Fin (k - 1),
      (∑ p : Fin ((2 ^ k) ^ (g.val + 1) / 2), cost k 1 (Sum.inr ⟨g, Sum.inl p⟩)) +
        ∑ q : Fin ((2 ^ k) ^ (g.val + 1)), cost k 1 (Sum.inr ⟨g, Sum.inr q⟩) = 2 ^ g.val := by
    intro g
    simp only [cost1_p, cost1_q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact block_val k hk g.val
  rw [Finset.sum_congr rfl (fun g _ => hb g)]
  rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i) (k - 1)]
  have hg : (∑ i ∈ range (k - 1), (2 : ℝ) ^ i) = 2 ^ (k - 1) - 1 := by
    have := geom_sum_mul (2 : ℝ) (k - 1)
    norm_num at this
    exact this
  rw [hg]
  simp [cost]

theorem nw_sum (k : ℕ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ range m, ((2 : ℝ) ^ k) ^ i * weight k (i + 1) = 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [weight]
    · rw [sum_range_succ, ih h]
      simp only [weight, show m + 1 ≠ 1 by omega, if_false, show m + 1 - 2 = m - 1 by omega,
        show m + 1 - 1 = m by omega]
      have : ((2 : ℝ) ^ k) ^ m ≠ 0 := by positivity
      field_simp
      rw [show m = m - 1 + 1 by omega, pow_succ]
      simp only [show m - 1 + 1 - 1 = m - 1 by omega]
      ring

theorem weights_total (k : ℕ) (hk : 1 ≤ k) :
    ∑ b : T4Agent k, weight k (agentGroup b) = 2 ^ (k - 1) := by
  rw [Fintype.sum_sigma]
  have : ∀ g : Fin k, (∑ j : Fin ((2 ^ k) ^ g.val), weight k (agentGroup (⟨g, j⟩ : T4Agent k))) =
      ((2 : ℝ) ^ k) ^ g.val * weight k (g.val + 1) := by
    intro g
    simp [agentGroup, sum_const, card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun g _ => this g)]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((2 : ℝ) ^ k) ^ i * weight k (i + 1)) k]
  exact nw_sum k k hk

end G1T
end ChoresWMMS

open ChoresWMMS ChoresWMMS.G1T Finset in
theorem solution (k : ℕ) (hk : 1 ≤ k) (a : T4Agent k) (ha : T4.agentGroup a = 1) :
    (∀ (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)),
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inl p⟩) = T4.weight k (g.val + 2)) ∧
    (∀ (g : Fin (k - 1)) (q q' : Fin ((2 ^ k) ^ (g.val + 1))),
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q⟩) +
          (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q'⟩) = T4.weight k (g.val + 2)) ∧
    (thm4Instance k).v a (Sum.inl ()) = (thm4Instance k).w a ∧
    ∑ e, (thm4Instance k).v a e = ∑ b, (thm4Instance k).w b ∧
    ∑ b, (thm4Instance k).w b = 2 ^ (k - 1) := by
  have hv : ∀ x, (thm4Instance k).v a x = T4.cost k 1 x := by
    intro x; simp [thm4Instance, ha]
  have hw : ∑ b, (thm4Instance k).w b = 2 ^ (k - 1) := weights_total k hk
  refine ⟨?_, ?_, ?_, ?_, hw⟩
  · intro g p; rw [hv]; exact cost1_p k g p
  · intro g q q'; rw [hv, hv, cost1_q, cost1_q]; ring
  · rw [hv]; simp [thm4Instance, ha, T4.cost, T4.weight]
  · rw [hw, Finset.sum_congr rfl (fun x _ => hv x)]; exact items_total k hk
