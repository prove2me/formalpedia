-- Prove2me | solution 1 for FoundationsML.MultiClass.output_code_first_column_loss_and_top_selection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:27:40.34313+00:00
-- url     : https://prove2.me/submissions/49bedea8-7643-4342-9e89-c8f8190ef6d1

import Mathlib

open Finset

namespace CSCAux

/-- exchange lemma: a top selection of a given size maximizes the sum of selected values -/
lemma top_sum {k : ℕ} (g : Fin k → ℝ) (T T' : Finset (Fin k)) (hcard : T'.card = T.card)
    (htop : ∀ r ∈ T, ∀ r' ∉ T, g r' ≤ g r) : ∑ r ∈ T', g r ≤ ∑ r ∈ T, g r := by
  have h1 : ∑ r ∈ T', g r = ∑ r ∈ T' \ T, g r + ∑ r ∈ T' ∩ T, g r := by
    rw [← sum_union (disjoint_sdiff_inter T' T), sdiff_union_inter]
  have h2 : ∑ r ∈ T, g r = ∑ r ∈ T \ T', g r + ∑ r ∈ T ∩ T', g r := by
    rw [← sum_union (disjoint_sdiff_inter T T'), sdiff_union_inter]
  have hc : (T' \ T).card = (T \ T').card := by
    have a := card_sdiff_add_card_inter T' T
    have b := card_sdiff_add_card_inter T T'
    rw [inter_comm] at b; omega
  rw [h1, h2, inter_comm T' T]
  suffices ∑ r ∈ T' \ T, g r ≤ ∑ r ∈ T \ T', g r by linarith
  rcases (T \ T').eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, card_eq_zero] at hc; rw [he, hc]
  · set θ := (T \ T').inf' hne g
    have hA : ∑ r ∈ T' \ T, g r ≤ ∑ _r ∈ T' \ T, θ := by
      refine sum_le_sum fun r hr => ?_
      refine le_inf' hne _ fun s hs => htop s (mem_sdiff.1 hs).1 r (mem_sdiff.1 hr).2
    have hB : ∑ _r ∈ T \ T', θ ≤ ∑ r ∈ T \ T', g r :=
      sum_le_sum fun r hr => inf'_le g hr
    rw [sum_const, hc, ← sum_const] at hA
    linarith

end CSCAux

open CSCAux

theorem solution {m k : ℕ} (y : Fin m → Fin k) (h : Fin m → Bool) :
    let cnt : (Fin k → Bool) → Bool → ℝ := fun u b => ((univ.filter fun r => u r = b).card : ℝ)
    let a : Fin k → Bool → ℝ := fun r b =>
      ((univ.filter fun i => y i = r ∧ h i = b).card : ℝ) / m
    let ξ : (Fin k → Bool) → ℝ := fun u =>
      (1 / m) * ∑ i, (if u (y i) = h i then 1 / cnt u (h i) else 0)
    (∀ u, ξ u = ∑ r, a r (u r) / cnt u (u r)) ∧
    (∀ u u', cnt u' true = cnt u true →
      (∀ r r', u r = true → u r' = false →
        a r' true / cnt u true - a r' false / cnt u false ≤
          a r true / cnt u true - a r false / cnt u false) →
      ξ u' ≤ ξ u) := by
  intro cnt a ξ
  have hid : ∀ u, ξ u = ∑ r, a r (u r) / cnt u (u r) := by
    intro u
    simp only [ξ, a]
    rw [mul_sum]
    rw [← sum_fiberwise univ y]
    refine sum_congr rfl fun r _ => ?_
    have e : ∀ i ∈ univ.filter (fun i => y i = r),
        (1 / (m : ℝ)) * (if u (y i) = h i then 1 / cnt u (h i) else 0) =
        if h i = u r then 1 / (m : ℝ) * (1 / cnt u (u r)) else 0 := by
      intro i hi
      rw [(mem_filter.1 hi).2]
      by_cases hh : h i = u r
      · rw [if_pos hh.symm, if_pos hh, hh]
      · rw [if_neg (Ne.symm hh), if_neg hh, mul_zero]
    rw [sum_congr rfl e, sum_ite, sum_const_zero, add_zero, sum_const, filter_filter,
      nsmul_eq_mul]
    field_simp
  refine ⟨hid, fun u u' hc htop => ?_⟩
  have hcf : cnt u' false = cnt u false := by
    have e : ∀ v : Fin k → Bool, cnt v false = k - cnt v true := by
      intro v
      simp only [cnt]
      have := card_filter_add_card_filter_not (s := univ) (fun r => v r = true)
      simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at this
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
    rw [e, e, hc]
  set P := cnt u true
  set N := cnt u false
  set g : Fin k → ℝ := fun r => a r true / P - a r false / N with hg
  have hdec : ∀ v : Fin k → Bool, cnt v true = P → cnt v false = N →
      ξ v = ∑ r, a r false / N + ∑ r ∈ univ.filter (fun r => v r = true), g r := by
    intro v hvt hvf
    rw [hid v, sum_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    cases hv : v r
    · simp [hvf]
    · simp only [hvt, if_true, hg]; ring
  rw [hdec u' hc hcf, hdec u rfl rfl]
  have hcardN : (univ.filter fun r => u' r = true).card = (univ.filter fun r => u r = true).card := by
    have : ((univ.filter fun r => u' r = true).card : ℝ) = (univ.filter fun r => u r = true).card := hc
    exact_mod_cast this
  have := top_sum g (univ.filter fun r => u r = true) (univ.filter fun r => u' r = true) hcardN
    (fun r hr r' hr' => by
      have h1 : u r = true := (mem_filter.1 hr).2
      have h2 : u r' = false := by simpa using hr'
      exact htop r r' h1 h2)
  linarith
