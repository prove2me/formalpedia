-- Prove2me | solution 1 for ProperEqExtensive.Sec5.symbolic_compare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:44:55.926082+00:00
-- url     : https://prove2.me/submissions/1064014b-c85c-4d58-a6f6-3c6decc296b3

import Mathlib

namespace ProperEqExtensive.SYC

open Polynomial Filter Topology

lemma pos_iff (r : ℝ[X]) :
    (∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < r.eval ε) ↔ 0 < r.trailingCoeff := by
  by_cases hr : r = 0
  · subst hr
    simp only [eval_zero, lt_self_iff_false, trailingCoeff_zero, iff_false]
    intro h
    obtain ⟨ε, hε⟩ := (h.and self_mem_nhdsWithin).exists
    exact hε.1
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr 0
  simp only [map_zero, sub_zero] at hq hnd
  have hq0 : q.eval 0 ≠ 0 := by
    intro h; apply hnd; exact X_dvd_iff.2 (by simpa [coeff_zero_eq_eval_zero] using h)
  have htc : r.trailingCoeff = q.eval 0 := by
    have hqne : q ≠ 0 := by rintro rfl; simp at hq0
    have : q.natTrailingDegree = 0 := by
      apply natTrailingDegree_eq_zero.2; right; rwa [coeff_zero_eq_eval_zero]
    rw [hq, mul_comm, trailingCoeff, natTrailingDegree_mul_X_pow hqne, this, coeff_mul_X_pow,
      coeff_zero_eq_eval_zero]
  rw [htc]
  have hcont : Tendsto (fun ε => q.eval ε) (𝓝[>] (0:ℝ)) (𝓝 (q.eval 0)) :=
    (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  constructor
  · intro h
    by_contra hneg
    have hlt : q.eval 0 < 0 := lt_of_le_of_ne (not_lt.1 hneg) hq0
    have h2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), q.eval ε < 0 := hcont.eventually (gt_mem_nhds hlt)
    obtain ⟨ε, ⟨h1, h3⟩, h4⟩ := ((h.and h2).and self_mem_nhdsWithin).exists
    have h4 : (0:ℝ) < ε := h4
    rw [hq, eval_mul, eval_pow, eval_X] at h1
    have : 0 < ε ^ rootMultiplicity 0 r := pow_pos h4 _
    nlinarith
  · intro hpos
    have h2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < q.eval ε := hcont.eventually (lt_mem_nhds hpos)
    filter_upwards [h2, self_mem_nhdsWithin] with ε h3 h4
    rw [hq, eval_mul, eval_pow, eval_X]
    exact mul_pos (pow_pos h4 _) h3

lemma lex_iff (r : ℝ[X]) :
    0 < r.trailingCoeff ↔ ∃ k, (∀ j < k, r.coeff j = 0) ∧ 0 < r.coeff k := by
  constructor
  · intro h
    refine ⟨r.natTrailingDegree, fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj, h⟩
  · rintro ⟨k, hk, hpos⟩
    have hr : r ≠ 0 := by rintro rfl; simp at hpos
    have hle : r.natTrailingDegree ≤ k := natTrailingDegree_le_of_ne_zero hpos.ne'
    rcases hle.lt_or_eq with hlt | heq
    · exact absurd (hk _ hlt) (trailingCoeff_nonzero_iff_nonzero.2 hr)
    · rw [trailingCoeff, heq]; exact hpos

theorem main (p q : ℝ[X]) :
    ((∀ᶠ ε in 𝓝[>] (0:ℝ), p.eval ε < q.eval ε) ↔
        ∃ k, (∀ j < k, p.coeff j = q.coeff j) ∧ p.coeff k < q.coeff k) ∧
    ((∀ᶠ ε in 𝓝[>] (0:ℝ), p.eval ε = q.eval ε) ↔ p = q) := by
  constructor
  · have h := (pos_iff (q - p)).trans (lex_iff (q - p))
    simp only [eval_sub, sub_pos, coeff_sub, sub_eq_zero] at h
    refine h.trans ?_
    exact exists_congr fun k => and_congr (forall₂_congr fun j _ => eq_comm) Iff.rfl
  · constructor
    · intro h
      by_contra hne
      have hr : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      have hz : ∀ᶠ ε in 𝓝[>] (0:ℝ), (q - p).eval ε = 0 := by
        filter_upwards [h] with ε hε; simp [hε]
      have htc : (q - p).trailingCoeff ≠ 0 := trailingCoeff_nonzero_iff_nonzero.2 hr
      rcases htc.lt_or_gt with hneg | hpos
      · have h2 := (pos_iff (-(q - p))).2 (by rw [trailingCoeff, natTrailingDegree_neg, coeff_neg]; change 0 < -(q - p).trailingCoeff; linarith)
        obtain ⟨ε, h3, h4⟩ := (hz.and h2).exists
        simp only [eval_neg] at h4; linarith
      · have h2 := (pos_iff (q - p)).2 hpos
        obtain ⟨ε, h3, h4⟩ := (hz.and h2).exists
        linarith
    · rintro rfl; exact Eventually.of_forall fun _ => rfl

end ProperEqExtensive.SYC

theorem solution (p q : Polynomial ℝ) :
    ((∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), p.eval ε < q.eval ε) ↔
        ∃ k, (∀ j < k, p.coeff j = q.coeff j) ∧ p.coeff k < q.coeff k) ∧
    ((∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), p.eval ε = q.eval ε) ↔ p = q) :=
  ProperEqExtensive.SYC.main p q
