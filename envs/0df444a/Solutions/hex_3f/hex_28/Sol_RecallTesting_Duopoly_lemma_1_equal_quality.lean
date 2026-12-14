-- Prove2me | solution 1 for RecallTesting.Duopoly.lemma_1_equal_quality
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:15.447553+00:00
-- url     : https://prove2.me/submissions/2c39daca-27e6-481f-bc00-52b7f44b2b24

import Mathlib
import Definitions.hex_13.hex_d2.Def_RecallTesting_Duopoly_Model

open RecallTesting.Duopoly

private lemma buyers {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) :
    {t : ℝ | (0 ≤ t ∧ t ≤ 1) ∧ p ≤ t * q} = Set.Icc (p / q) 1 := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, ← div_le_iff₀ hq]
  exact ⟨fun ⟨⟨_, ht⟩, h⟩ => ⟨h, ht⟩,
    fun ⟨h, ht⟩ => ⟨⟨(div_nonneg hp hq.le).trans h, ht⟩, h⟩⟩

private lemma higherRevenue {q p r : ℝ} (h : r < p) : revenue q p q r = 0 := by
  simp [revenue, demand, sub_lt_sub_iff_left, sub_right_inj, h.not_gt, h.ne']

private lemma lowerRevenue {q p r : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (h : p < r) (hpq : p < q) :
    revenue q p q r = p * (1 - p / q) := by
  simp [revenue, demand, sub_lt_sub_iff_left, sub_right_inj, h, h.ne,
    buyers hq hp, ENNReal.toReal_ofReal (sub_nonneg.mpr ((div_lt_one hq).mpr hpq).le)]

private lemma tieRevenue {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) :
    revenue q p q p = p * (1 / 2 * max (1 - p / q) 0) := by
  simp [revenue, demand, buyers hq hp, ENNReal.toReal_ofReal']

private lemma undercut {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    ∃ x : ℝ, 0 ≤ x ∧ 0 < revenue q x q r ∧ revenue q r q r < revenue q x q r := by
  rw [tieRevenue hq hr.le]
  by_cases hrq : r ≤ q
  · have hx : 0 < 3 * r / 4 := by positivity
    have hxr : 3 * r / 4 < r := by linarith
    have hxq := hxr.trans_le hrq
    have hd := sub_pos.mpr ((div_lt_one hq).mpr hxq)
    refine ⟨3 * r / 4, hx.le, ?_⟩
    rw [lowerRevenue hq hx.le hxr hxq, max_eq_left (sub_nonneg.mpr ((div_le_one hq).mpr hrq))]
    refine ⟨mul_pos hx hd, ?_⟩
    calc
      r * (1 / 2 * (1 - r / q)) = r / 2 * (1 - r / q) := by ring
      _ ≤ r / 2 * (1 - 3 * r / 4 / q) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hxr.le hq.le) 1)
          (by positivity)
      _ < _ := mul_lt_mul_of_pos_right (by linarith) hd
  · have hx : 0 < q / 2 := by positivity
    have hxq : q / 2 < q := by linarith
    have hd := sub_pos.mpr ((div_lt_one hq).mpr hxq)
    refine ⟨q / 2, hx.le, ?_⟩
    rw [lowerRevenue hq hx.le (hxq.trans (lt_of_not_ge hrq)) hxq,
      max_eq_right (sub_nonpos.mpr ((one_le_div hq).mpr (le_of_not_ge hrq))), mul_zero, mul_zero]
    exact ⟨mul_pos hx hd, mul_pos hx hd⟩

private lemma bestResponse {q p r : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (hr : 0 < r)
    (h : ∀ x : ℝ, 0 ≤ x → revenue q x q r ≤ revenue q p q r) : 0 < p ∧ p < r := by
  obtain ⟨x, hx, hpos, htie⟩ := undercut hq hr
  have hrev := hpos.trans_le (h x hx)
  constructor
  · exact hp.lt_of_ne (by rintro rfl; simp [revenue] at hrev)
  · rcases lt_trichotomy p r with hlt | rfl | hgt
    · exact hlt
    · exact (htie.not_ge (h x hx)).elim
    · rw [higherRevenue hgt] at hrev
      exact (lt_irrefl _ hrev).elim

theorem solution (q : ℝ) (hq : 0 < q) :
    IsPriceEq q q 0 0 ∧ (∀ p p' : ℝ, IsPriceEq q q p p' → p = 0 ∧ p' = 0) ∧
    eqPrice q q = 0 ∧ periodProfit q q = 0 := by
  have hz : ∀ x : ℝ, 0 ≤ x → revenue q x q 0 ≤ revenue q 0 q 0 := by
    intro x hx
    rcases hx.eq_or_lt with rfl | h
    · exact le_rfl
    · rw [higherRevenue h]
      simp [revenue]
  refine ⟨⟨le_rfl, le_rfl, hz, hz⟩, ?_, by simp [eqPrice], by simp [periodProfit, eqPrice, revenue]⟩
  rintro p p' ⟨hp, hp', h, h'⟩
  have zero : p = 0 := by
    by_contra hne
    obtain ⟨hpos, hlt⟩ := bestResponse hq hp' (hp.lt_of_ne (Ne.symm hne)) h'
    exact hlt.not_ge (bestResponse hq hp hpos h).2.le
  refine ⟨zero, ?_⟩
  by_contra hne
  exact (bestResponse hq hp (hp'.lt_of_ne (Ne.symm hne)) h).1.ne zero.symm
