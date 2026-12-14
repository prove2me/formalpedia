-- Prove2me | solution 1 for PlatformEntry.Regimes.lemma3_a
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:49.125562+00:00
-- url     : https://prove2.me/submissions/7c7e5b06-640e-472c-9464-50dc62fabea0

import Mathlib
import Definitions.hex_1c.hex_ab.Def_PlatformEntry_Regimes_Model

open PlatformEntry.Regimes

private lemma quadratic_threshold {a b c : ℝ} (hc : c ≤ 0) (hd : 0 ≤ b + 2 * a) :
    ∃ t : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (0 < a * x ^ 2 + b * x + c ↔ t < x) := by
  let q (x : ℝ) := a * x ^ 2 + b * x + c
  let S := Set.Icc (0 : ℝ) 1 ∩ {x | q x ≤ 0}
  have hq : Continuous q := by unfold q; fun_prop
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hq continuous_const)
  have hzero : q 0 ≤ 0 := by simpa [q] using hc
  obtain ⟨t, ht, hmax⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, hzero⟩
  refine ⟨t, ?_⟩
  intro x hx hx1
  change 0 < q x ↔ t < x
  constructor
  · intro hp
    by_contra! hxt
    have ht1 : t ≤ 1 := ht.1.2
    have hqt : q t ≤ 0 := ht.2
    rcases le_total a 0 with ha | ha
    · have hs : 0 ≤ b + a * (x + t) := by
        have hsum : x + t - 2 ≤ 0 := by linarith
        nlinarith only [hd, mul_nonneg_of_nonpos_of_nonpos ha hsum]
      have hdiff : q t - q x = (t - x) * (b + a * (x + t)) := by unfold q; ring
      exact (not_lt_of_ge (sub_nonneg.mp (hdiff.symm ▸
        mul_nonneg (sub_nonneg.mpr hxt) hs))) (hqt.trans_lt hp)
    · have ht0 : 0 < t := by
        rcases hx.eq_or_lt with he | hx'
        · rw [← he] at hp
          exact (hzero.not_gt hp).elim
        · exact hx'.trans_le hxt
      have hs : 0 ≤ a * x * t - c := sub_nonneg.mpr (hc.trans (by positivity))
      have hdiff : x * q t - t * q x = (t - x) * (a * x * t - c) := by unfold q; ring
      have hle : t * q x ≤ x * q t := by
        rw [← sub_nonneg, hdiff]
        exact mul_nonneg (sub_nonneg.mpr hxt) hs
      exact (mul_pos ht0 hp).not_ge (hle.trans (mul_nonpos_of_nonneg_of_nonpos hx hqt))
  · intro htx
    exact lt_of_not_ge fun hn => htx.not_ge (hmax (show x ∈ S from ⟨⟨hx, hx1⟩, hn⟩))

theorem solution :
    ∀ f β : ℝ, 0 ≤ f → f < 1 → 0 ≤ β → β ≤ 1 →
      ∃ δt : ℝ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → (0 < P11 δ f β ↔ δt < δ) := by
  intro f β hf hf1 hβ hβ1
  let a := 8 * f - 4 * β + 2 * β ^ 2 * (1 - f ^ 2)
  let b := 8 - 4 * β - 8 * β * f - 2 * β ^ 2 * f + 2 * β ^ 3 * f * (1 + f)
  let c := -β * (2 - β * (1 + f)) * (4 - β ^ 2 * (1 + f))
  have hP (x : ℝ) : P11 x f β = a * x ^ 2 + b * x + c := by
    unfold P11 a b c
    ring
  have hβ2 : β ^ 2 ≤ 1 := pow_le_one₀ hβ hβ1
  have hc : c ≤ 0 := by
    have h₁ : 0 ≤ 2 - β * (1 + f) :=
      sub_nonneg.mpr ((mul_le_of_le_one_left (by positivity) hβ1).trans (by linarith))
    have h₂ : 0 ≤ 4 - β ^ 2 * (1 + f) :=
      sub_nonneg.mpr ((mul_le_of_le_one_left (by positivity) hβ2).trans (by linarith))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) h₁) h₂
  have hd : 0 ≤ b + 2 * a := by
    have h₁ := sub_nonneg.mpr hβ1
    have h₂ := sub_nonneg.mpr hβ2
    have h₃ := sub_nonneg.mpr hf1.le
    have h₄ : 0 ≤ 2 - β := by linarith
    rw [show b + 2 * a = 4 * (1 - β) * (2 - β) +
        f * (2 + 8 * (1 - β) + 6 * (1 - β ^ 2) + 4 * β ^ 2 * (1 - f) +
          2 * β ^ 3 * (1 + f)) by unfold a b; ring]
    positivity
  simp_rw [hP]
  exact quadratic_threshold hc hd
