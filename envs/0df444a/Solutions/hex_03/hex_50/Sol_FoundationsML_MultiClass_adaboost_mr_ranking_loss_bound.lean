-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_ranking_loss_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:46:26.817302+00:00
-- url     : https://prove2.me/submissions/7db8a2a2-5eff-499a-8608-89dcb64e7778

import Mathlib

open Finset in
theorem solution (m k T : ℕ) (hm : 0 < m) (Y : Fin m → Finset (Fin k))
    (hY : ∀ i, (Y i).Nonempty ∧ (univ \ Y i).Nonempty)
    (α : ℕ → ℝ) (h : ℕ → Fin m → Fin k → ℝ) (D : ℕ → Fin m → Fin k → Fin k → ℝ) (Z : ℕ → ℝ)
    (hD0 : ∀ i l0 l1, D 0 i l0 l1 = if l0 ∈ univ \ Y i ∧ l1 ∈ Y i then
      1 / ((m : ℝ) * (Y i).card * (univ \ Y i).card) else 0)
    (hZ : ∀ t, Z t = ∑ i, ∑ l0, ∑ l1, D t i l0 l1 *
      Real.exp (1 / 2 * α t * (h t i l0 - h t i l1)))
    (hD : ∀ t i l0 l1, D (t + 1) i l0 l1 = D t i l0 l1 *
      Real.exp (1 / 2 * α t * (h t i l0 - h t i l1)) / Z t) :
    (1 / (m : ℝ)) * ∑ i, (((univ \ Y i) ×ˢ Y i).filter (fun p =>
        ∑ t ∈ range T, α t * h t i p.2 ≤ ∑ t ∈ range T, α t * h t i p.1)).card /
      (((Y i).card : ℝ) * (univ \ Y i).card) ≤ ∏ t ∈ range T, Z t := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- nonnegativity, total mass one, positive normalizers
  have hZpos_of : ∀ t, (∀ i l0 l1, 0 ≤ D t i l0 l1) → ∑ i, ∑ l0, ∑ l1, D t i l0 l1 = 1 →
      0 < Z t := by
    intro t hnn hs
    obtain ⟨i, l0, l1, hp⟩ : ∃ i l0 l1, 0 < D t i l0 l1 := by
      by_contra hc
      push Not at hc
      have : ∑ i, ∑ l0, ∑ l1, D t i l0 l1 ≤ 0 :=
        sum_nonpos fun i _ => sum_nonpos fun l0 _ => sum_nonpos fun l1 _ => hc i l0 l1
      linarith
    have hterm : ∀ i l0 l1, 0 ≤ D t i l0 l1 * Real.exp (1 / 2 * α t * (h t i l0 - h t i l1)) :=
      fun i l0 l1 => mul_nonneg (hnn i l0 l1) (Real.exp_pos _).le
    rw [hZ t]
    calc (0 : ℝ) < D t i l0 l1 * Real.exp (1 / 2 * α t * (h t i l0 - h t i l1)) :=
          mul_pos hp (Real.exp_pos _)
      _ ≤ ∑ l1', D t i l0 l1' * Real.exp (1 / 2 * α t * (h t i l0 - h t i l1')) :=
          single_le_sum (fun l1' _ => hterm i l0 l1') (mem_univ l1)
      _ ≤ ∑ l0', ∑ l1', D t i l0' l1' * Real.exp (1 / 2 * α t * (h t i l0' - h t i l1')) :=
          single_le_sum (f := fun l0' => ∑ l1', D t i l0' l1' *
            Real.exp (1 / 2 * α t * (h t i l0' - h t i l1')))
            (fun l0' _ => sum_nonneg fun l1' _ => hterm i l0' l1') (mem_univ l0)
      _ ≤ _ :=
          single_le_sum (f := fun i' => ∑ l0', ∑ l1', D t i' l0' l1' *
            Real.exp (1 / 2 * α t * (h t i' l0' - h t i' l1')))
            (fun i' _ => sum_nonneg fun l0' _ => sum_nonneg fun l1' _ => hterm i' l0' l1')
            (mem_univ i)
  -- inner double sums of D 0
  have hinner : ∀ i (E : Fin k → Fin k → ℝ), ∑ l0, ∑ l1, D 0 i l0 l1 * E l0 l1 =
      1 / ((m : ℝ) * (Y i).card * (univ \ Y i).card) *
        ∑ l0 ∈ univ \ Y i, ∑ l1 ∈ Y i, E l0 l1 := by
    intro i E
    simp only [hD0, ite_and, ite_mul, zero_mul]
    have hrow : ∀ l0, ∑ l1, (if l0 ∈ univ \ Y i then (if l1 ∈ Y i then
        1 / ((m : ℝ) * (Y i).card * (univ \ Y i).card) * E l0 l1 else 0) else 0) =
        if l0 ∈ univ \ Y i then
          1 / ((m : ℝ) * (Y i).card * (univ \ Y i).card) * ∑ l1 ∈ Y i, E l0 l1 else 0 := by
      intro l0
      split_ifs
      · rw [sum_ite_mem, univ_inter, mul_sum]
      · simp
    rw [sum_congr rfl (fun l0 _ => hrow l0), sum_ite_mem, univ_inter, mul_sum]
  have hstep : ∀ t, (∀ i l0 l1, 0 ≤ D t i l0 l1) ∧ ∑ i, ∑ l0, ∑ l1, D t i l0 l1 = 1 := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun i l0 l1 => ?_, ?_⟩
      · rw [hD0]; split_ifs
        · positivity
        · exact le_rfl
      · have := fun i => hinner i (fun _ _ => 1)
        simp only [mul_one] at this
        simp only [this, sum_const, nsmul_eq_mul, mul_one]
        have : ∀ i, 1 / ((m : ℝ) * (Y i).card * (univ \ Y i).card) *
            (((univ \ Y i).card : ℝ) * (Y i).card) = 1 / m := by
          intro i
          have h1 : (0 : ℝ) < (Y i).card := by exact_mod_cast (hY i).1.card_pos
          have h2 : (0 : ℝ) < (univ \ Y i).card := by exact_mod_cast (hY i).2.card_pos
          field_simp
        simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    | succ t ih =>
      have hZt := hZpos_of t ih.1 ih.2
      refine ⟨fun i l0 l1 => ?_, ?_⟩
      · rw [hD]; exact div_nonneg (mul_nonneg (ih.1 i l0 l1) (Real.exp_pos _).le) hZt.le
      · simp_rw [hD, ← sum_div]
        rw [← hZ, div_self hZt.ne']
  have hZpos : ∀ t, 0 < Z t := fun t => hZpos_of t (hstep t).1 (hstep t).2
  -- closed form
  have hclosed : ∀ t i l0 l1, D t i l0 l1 = D 0 i l0 l1 *
      Real.exp (1 / 2 * (∑ s ∈ range t, α s * h s i l0 - ∑ s ∈ range t, α s * h s i l1)) /
        ∏ s ∈ range t, Z s := by
    intro t
    induction t with
    | zero => intro i l0 l1; simp
    | succ t ih =>
      intro i l0 l1
      rw [hD, ih, sum_range_succ, sum_range_succ, prod_range_succ]
      have hZt := hZpos t
      have hP : 0 < ∏ s ∈ range t, Z s := prod_pos (fun s _ => hZpos s)
      have hexp : Real.exp (1 / 2 * (∑ s ∈ range t, α s * h s i l0 + α t * h t i l0 -
            (∑ s ∈ range t, α s * h s i l1 + α t * h t i l1))) =
          Real.exp (1 / 2 * (∑ s ∈ range t, α s * h s i l0 - ∑ s ∈ range t, α s * h s i l1)) *
            Real.exp (1 / 2 * α t * (h t i l0 - h t i l1)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      field_simp
  set P := ∏ t ∈ range T, Z t with hPdef
  have hP : 0 < P := prod_pos (fun s _ => hZpos s)
  set f : Fin m → Fin k → ℝ := fun i l => ∑ t ∈ range T, α t * h t i l with hf
  -- total weighted exponential loss equals P
  have htot : ∑ i, ∑ l0, ∑ l1, D 0 i l0 l1 * Real.exp (1 / 2 * (f i l0 - f i l1)) = P := by
    have : ∀ i l0 l1, D 0 i l0 l1 * Real.exp (1 / 2 * (f i l0 - f i l1)) = D T i l0 l1 * P := by
      intro i l0 l1
      rw [hclosed T i l0 l1, ← hPdef]
      field_simp
      rfl
    simp only [this, ← sum_mul, (hstep T).2, one_mul]
  rw [← htot, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [hinner i (fun l0 l1 => Real.exp (1 / 2 * (f i l0 - f i l1)))]
  have h1 : (0 : ℝ) < (Y i).card := by exact_mod_cast (hY i).1.card_pos
  have h2 : (0 : ℝ) < (univ \ Y i).card := by exact_mod_cast (hY i).2.card_pos
  have hcard : ((((univ \ Y i) ×ˢ Y i).filter (fun p =>
        ∑ t ∈ range T, α t * h t i p.2 ≤ ∑ t ∈ range T, α t * h t i p.1)).card : ℝ) ≤
      ∑ l0 ∈ univ \ Y i, ∑ l1 ∈ Y i, Real.exp (1 / 2 * (f i l0 - f i l1)) := by
    rw [card_filter, Nat.cast_sum, sum_product]
    refine sum_le_sum fun l0 _ => sum_le_sum fun l1 _ => ?_
    split_ifs with hle
    · rw [Nat.cast_one]
      apply Real.one_le_exp
      simp only [hf] at hle ⊢
      linarith
    · rw [Nat.cast_zero]; exact (Real.exp_pos _).le
  have e : ∀ A B C : ℝ, 1 / (m : ℝ) * (A / (B * C)) = 1 / ((m : ℝ) * B * C) * A := by
    intro A B C; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hcard (one_div_pos.2 (mul_pos (mul_pos hmR h1) h2)).le
