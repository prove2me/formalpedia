-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_leaf_labeling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:01:28.936213+00:00
-- url     : https://prove2.me/submissions/9ce02205-33b4-40ba-9aa4-5a80f661098f

import Mathlib

theorem solution {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (yl : Fin n → Fin k) (c : Fin k)
    (hc : ∀ l, (Finset.univ.filter (fun i => yl i = l)).card ≤
      (Finset.univ.filter (fun i => yl i = c)).card)
    (yr : Fin n → ℝ) :
    (∀ c' : Fin k, (Finset.univ.filter (fun i => yl i ≠ c)).card ≤
      (Finset.univ.filter (fun i => yl i ≠ c')).card) ∧
    ((Finset.univ.filter (fun i => yl i ≠ c)).card : ℝ) =
      n * (1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun l : Fin k => ((Finset.univ.filter (fun i => yl i = l)).card : ℝ) / n)) ∧
    (∀ a : ℝ, ∑ i, (yr i - (∑ j, yr j) / n) ^ 2 ≤ ∑ i, (yr i - a) ^ 2) := by
  have hcompl : ∀ l : Fin k, (Finset.univ.filter (fun i => yl i ≠ l)).card =
      n - (Finset.univ.filter (fun i => yl i = l)).card := by
    intro l
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => yl i = l)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have h2 : (Finset.univ.filter (fun i => yl i ≠ l)).card =
        (Finset.univ.filter (fun i => ¬ yl i = l)).card := rfl
    omega
  have hle : ∀ l : Fin k, (Finset.univ.filter (fun i => yl i = l)).card ≤ n := by
    intro l
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  refine ⟨fun c' => ?_, ?_, fun a => ?_⟩
  · rw [hcompl, hcompl]; have := hc c'; omega
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun l : Fin k => ((Finset.univ.filter (fun i => yl i = l)).card : ℝ) / n) =
        ((Finset.univ.filter (fun i => yl i = c)).card : ℝ) / n := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun l _ => ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast hc l) hn'.le
      · exact Finset.le_sup' (fun l : Fin k =>
          ((Finset.univ.filter (fun i => yl i = l)).card : ℝ) / n) (Finset.mem_univ c)
    rw [hsup, hcompl, Nat.cast_sub (hle c)]
    field_simp
  · set μ := (∑ j, yr j) / n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsum : ∑ i, (yr i - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [μ]; field_simp; ring
    have : ∑ i, (yr i - a) ^ 2 = ∑ i, (yr i - μ) ^ 2 + n * (μ - a) ^ 2 := by
      have e : ∀ i, (yr i - a) ^ 2 = (yr i - μ) ^ 2 + 2 * (μ - a) * (yr i - μ) + (μ - a) ^ 2 :=
        fun i => by ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [this]
    have : 0 ≤ (n : ℝ) * (μ - a) ^ 2 := by positivity
    linarith
