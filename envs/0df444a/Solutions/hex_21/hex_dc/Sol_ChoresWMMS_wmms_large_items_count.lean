-- Prove2me | solution 1 for ChoresWMMS.wmms_large_items_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:40:55.202478+00:00
-- url     : https://prove2.me/submissions/6b4dcd15-a213-4c43-bc63-643c9e4178d9

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) :
    (univ.filter (fun e => WMMS I i < I.v i e)).card ≤ ∑ j, (⌈I.w j / I.w i⌉₊ - 1) := by
  classical
  have hpos := hI.1
  set W := WMMS I i with hWdef
  set S := univ.filter (fun e => W < I.v i e) with hS
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (M → N)))
    univ_nonempty (fun B => unfairness I i B)
  have hbund : ∀ j, I.cost i (bundle A j) ≤ I.w j * W / I.w i := by
    intro j
    have h1 := Finset.le_sup' (fun k => I.cost i (bundle A k) / I.w k) (mem_univ j)
    have hW : W = I.w i * unfairness I i A := by rw [hWdef]; unfold WMMS; rw [hA]
    have hu : unfairness I i A = W / I.w i := by
      rw [hW]; field_simp [ne_of_gt (hpos i)]
    have h2 : I.cost i (bundle A j) / I.w j ≤ W / I.w i := by rw [← hu]; exact h1
    rw [div_le_div_iff₀ (hpos j) (hpos i)] at h2
    rw [le_div_iff₀ (hpos i)]
    linarith
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ) (fun e _ => mem_univ (A e))]
  apply sum_le_sum
  intro j _
  set Sj := S.filter (fun e => A e = j) with hSj
  rcases Sj.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  · have hlt : (Sj.card : ℝ) * W < I.cost i (bundle A j) := by
      have h1 : ∑ e ∈ Sj, W < ∑ e ∈ Sj, I.v i e :=
        sum_lt_sum_of_nonempty hne fun e he => by
          simp only [hSj, hS, mem_filter, mem_univ, true_and] at he; exact he.1
      have h2 : ∑ e ∈ Sj, I.v i e ≤ I.cost i (bundle A j) := by
        unfold Instance.cost bundle
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he; simp only [hSj, hS, mem_filter, mem_univ, true_and] at he ⊢; exact he.2
        · intro e _ _; exact hI.2 i e
      rw [sum_const, nsmul_eq_mul] at h1
      linarith
    obtain ⟨e0, he0⟩ := hne
    have he0' : W < I.v i e0 ∧ A e0 = j := by
      simp only [hSj, hS, mem_filter, mem_univ, true_and] at he0; exact he0
    have hve : I.v i e0 ≤ I.cost i (bundle A j) := by
      unfold Instance.cost bundle
      exact single_le_sum (f := fun e => I.v i e) (fun e _ => hI.2 i e) (by simp [he0'.2])
    have hcnn : 0 ≤ I.cost i (bundle A j) := sum_nonneg fun e _ => hI.2 i e
    have hb := hbund j
    rw [le_div_iff₀ (hpos i)] at hb
    have hW0 : 0 < W := by
      by_contra hc; push Not at hc
      have h1 : I.w j * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hpos j)) hc
      have h2 : I.cost i (bundle A j) * I.w i ≤ 0 := le_trans hb h1
      have h3 : I.cost i (bundle A j) ≤ 0 := by
        by_contra h4; push Not at h4; nlinarith [hpos i]
      have hWnn : 0 ≤ W := by
        by_contra h7; push Not at h7
        have : I.w j * W < 0 := mul_neg_of_pos_of_neg (hpos j) h7
        nlinarith [hpos i]
      linarith [he0'.1]
    have hcard : (Sj.card : ℝ) < I.w j / I.w i := by
      rw [lt_div_iff₀ (hpos i)]
      have h5 : (Sj.card : ℝ) * W * I.w i < I.w j * W := by nlinarith [hpos i]
      have h6 : (Sj.card : ℝ) * I.w i * W < I.w j * W := by linarith
      exact lt_of_mul_lt_mul_right h6 (le_of_lt hW0)
    have hceil : Sj.card < ⌈I.w j / I.w i⌉₊ := by
      have := lt_of_lt_of_le hcard (Nat.le_ceil _)
      exact_mod_cast this
    omega
