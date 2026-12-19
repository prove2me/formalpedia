-- Prove2me | solution 1 for ChoresWMMS.thm4_instance_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:02:13.096778+00:00
-- url     : https://prove2.me/submissions/58fccb9c-7bb0-4b88-97af-2b4be93bd95d

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS
namespace IC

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

theorem agents_count (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    (univ.filter (fun a : T4Agent k => agentGroup a = i)).card = (2 ^ k) ^ (i - 1) := by
  rw [card_filter, Fintype.sum_sigma]
  simp only [agentGroup, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  set g0 : Fin k := ⟨i - 1, by omega⟩
  rw [Finset.sum_eq_single g0]
  · simp [g0, show i - 1 + 1 = i by omega]
  · intro g _ hg
    have : g.val + 1 ≠ i := by intro h; apply hg; apply Fin.ext; simp [g0]; omega
    simp [this]
  · intro h; exact absurd (mem_univ g0) h

theorem items_count (k i : ℕ) (hi : 2 ≤ i) (hik : i ≤ k) :
    (univ.filter (fun x : T4Item k => itemGroup x = i)).card =
      (2 ^ k) ^ (i - 1) / 2 + (2 ^ k) ^ (i - 1) ∧
    (univ.filter (fun x : T4Item k => isM2 i x = true)).card = (2 ^ k) ^ (i - 1) := by
  set g0 : Fin (k - 1) := ⟨i - 2, by omega⟩
  have hg0 : g0.val + 1 = i - 1 := by simp [g0]; omega
  constructor
  · rw [card_filter, sum_items]
    simp only [itemGroup, show (1 : ℕ) ≠ i by omega, if_false, zero_add, sum_boole]
    rw [Finset.sum_eq_single g0]
    · simp [g0, show i - 2 + 2 = i by omega, hg0]
    · intro g _ hg
      have : g.val + 2 ≠ i := by intro h; apply hg; apply Fin.ext; simp [g0]; omega
      simp [this]
    · intro h; exact absurd (mem_univ g0) h
  · rw [card_filter, sum_items]
    simp only [isM2, Bool.false_eq_true, if_false, zero_add, sum_const_zero, decide_eq_true_eq]
    rw [Finset.sum_eq_single g0]
    · simp [g0, show i - 2 + 2 = i by omega, hg0]
    · intro g _ hg
      have : g.val + 2 ≠ i := by intro h; apply hg; apply Fin.ext; simp [g0]; omega
      simp [this]
    · intro h; exact absurd (mem_univ g0) h

end IC
end ChoresWMMS

open ChoresWMMS ChoresWMMS.IC Finset in
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    (∀ i, 1 ≤ i → i ≤ k →
      (univ.filter (fun a : T4Agent k => T4.agentGroup a = i)).card = (2 ^ k) ^ (i - 1)) ∧
    (univ.filter (fun x : T4Item k => T4.itemGroup x = 1)).card = T4.blockSize k 1 ∧
    (∀ i, 2 ≤ i → i ≤ k →
      (univ.filter (fun x : T4Item k => T4.itemGroup x = i)).card = T4.blockSize k i ∧
      (univ.filter (fun x : T4Item k => T4.isM2 i x = true)).card = (2 ^ k) ^ (i - 1)) ∧
    (∀ i, 2 ≤ i → i ≤ k →
      (((2 ^ k) ^ (i - 1) : ℕ) : ℝ) * T4.weight k i = 2 ^ (i - 2)) := by
  refine ⟨agents_count k, ?_, ?_, ?_⟩
  · rw [card_filter, sum_items]
    simp [T4.itemGroup, T4.blockSize]
  · intro i hi hik
    obtain ⟨h1, h2⟩ := items_count k i hi hik
    refine ⟨?_, h2⟩
    rw [h1]
    have : 2 ∣ (2 ^ k) ^ (i - 1) := dvd_pow (dvd_pow_self 2 (by omega)) (by omega)
    simp only [T4.blockSize, show i ≠ 1 by omega, if_false]
    omega
  · intro i hi hik
    simp only [T4.weight, show i ≠ 1 by omega, if_false]
    have : ((2 : ℝ) ^ k) ^ (i - 1) ≠ 0 := by positivity
    push_cast
    field_simp
