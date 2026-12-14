-- Prove2me | solution 1 for NesterovRCD.Accelerated.ab_growth
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:57.820866+00:00
-- url     : https://prove2.me/submissions/342d842d-292e-46db-b095-96a0ec018ba7

import Mathlib
import Definitions.hex_9b.hex_33.Def_NesterovRCD_HighProb_Basic
import Definitions.hex_78.hex_83.Def_NesterovRCD_Accelerated_ACDM

open NesterovRCD.Accelerated

private lemma gamma_spec {n : ℕ} {σ a b : ℝ} (hn : 0 < (n : ℝ))
    (hσ : 0 < σ) (hσn : σ < (n : ℝ) ^ 2) (ha : 0 < a) (hb : 0 < b) :
    let g := gammaOf n σ a b
    0 < g ∧ 0 < 1 - g * σ / n ∧
      g ^ 2 = g / n + (1 - g * σ / n) * (a ^ 2 / b ^ 2) := by
  intro g
  let x := a ^ 2 / b ^ 2
  let c := (1 - σ * x) / n
  have hx : 0 < x := by unfold x; positivity
  have hg : g = (c + Real.sqrt (c ^ 2 + 4 * x)) / 2 := by
    simp only [g, gammaOf, c, x, mul_div_assoc]
  have hsq := Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 * x by positivity)
  have hgpos : 0 < g := by
    have hc : -c < Real.sqrt (c ^ 2 + 4 * x) := by
      by_contra! h
      nlinarith only [hsq, hx, mul_self_le_mul_self (Real.sqrt_nonneg _) h]
    rw [hg]
    linarith only [hc]
  have heq : g ^ 2 = g / n + (1 - g * σ / n) * x := by
    calc
      g ^ 2 = c * g + x := by rw [hg]; nlinarith only [hsq]
      _ = _ := by unfold c; ring
  refine ⟨hgpos, ?_, heq⟩
  by_contra! h
  have hle : g ^ 2 ≤ g / n := heq.le.trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h hx.le))
  have hgu : g ≤ (n : ℝ)⁻¹ := by
    apply le_of_mul_le_mul_left _ hgpos
    rwa [← sq, ← div_eq_mul_inv]
  have hlt : g * σ < (n : ℝ) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgu hσ.le)
    rwa [inv_mul_eq_div, div_lt_iff₀ hn, ← sq]
  exact (sub_pos.mpr ((div_lt_one hn).mpr hlt)).not_ge h

private lemma growth_of_squares {x y u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 0 < t) (hu2 : u ^ 2 = x ^ 2 + 2 * t * u * v)
    (hv2 : v ^ 2 = y ^ 2 + 2 * t * u * v) :
    x + t * y ≤ u ∧ y + t * x ≤ v := by
  have h₁ : x + t * v ≤ u := by
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [hu2, sq_nonneg (u - x)]
  have h₂ : y + t * u ≤ v := by
    apply le_of_mul_le_mul_left _ hv
    nlinarith only [hv2, sq_nonneg (v - y)]
  have hx : x ≤ u := (le_add_of_nonneg_right (mul_pos ht hv).le).trans h₁
  have hy : y ≤ v := (le_add_of_nonneg_right (mul_pos ht hu).le).trans h₂
  exact ⟨(add_le_add le_rfl (mul_le_mul_of_nonneg_left hy ht.le)).trans h₁,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx ht.le)).trans h₂⟩

private lemma ab_step {n : ℕ} {σ : ℝ} (hn : 0 < (n : ℝ))
    (hσ : 0 < σ) (hσn : σ < (n : ℝ) ^ 2) (k : ℕ)
    (ha : 0 < acdmA n σ k) (hb : 0 < acdmB n σ k) :
    let s := Real.sqrt σ
    let t := s / (2 * n)
    0 < acdmA n σ (k + 1) ∧ 0 < acdmB n σ (k + 1) ∧
      s * acdmA n σ k + t * acdmB n σ k ≤ s * acdmA n σ (k + 1) ∧
      acdmB n σ k + t * (s * acdmA n σ k) ≤ acdmB n σ (k + 1) := by
  intro s t
  let a := acdmA n σ k
  let b := acdmB n σ k
  let g := gammaOf n σ a b
  let β := 1 - g * σ / n
  let b' := b / Real.sqrt β
  let a' := g * b'
  change 0 < a at ha
  change 0 < b at hb
  obtain ⟨hg, hβ, hg2⟩ : 0 < g ∧ 0 < β ∧ g ^ 2 = g / n + β * (a ^ 2 / b ^ 2) :=
    gamma_spec hn hσ hσn ha hb
  have hb' : 0 < b' := div_pos hb (Real.sqrt_pos.mpr hβ)
  have ha' : 0 < a' := mul_pos hg hb'
  have hs : 0 < s := Real.sqrt_pos.mpr hσ
  have hs2 : s ^ 2 = σ := Real.sq_sqrt hσ.le
  have ht : 0 < t := by unfold t; positivity
  have hscale : β * b' ^ 2 = b ^ 2 := by
    unfold b'
    rw [div_pow, Real.sq_sqrt hβ.le, mul_div_cancel₀ _ hβ.ne']
  have ha2 : a' ^ 2 = a ^ 2 + g / n * b' ^ 2 := by
    calc
      a' ^ 2 = (g / n + β * (a ^ 2 / b ^ 2)) * b' ^ 2 := by
        unfold a'
        rw [mul_pow, hg2]
      _ = (a ^ 2 / b ^ 2) * (β * b' ^ 2) + g / n * b' ^ 2 := by ring
      _ = _ := by rw [hscale, div_mul_cancel₀ _ (by positivity : b ^ 2 ≠ 0)]
  have hinc : 2 * t * (s * a') * b' = σ * (g / n * b' ^ 2) := by
    calc
      _ = s ^ 2 * (g / n * b' ^ 2) := by unfold t a'; ring
      _ = _ := by rw [hs2]
  refine ⟨ha', hb', growth_of_squares (x := s * a) (y := b) (u := s * a') (v := b')
    (mul_pos hs ha') hb' ht ?_ ?_⟩
  · rw [hinc, mul_pow s a', mul_pow s a, hs2, ha2, mul_add]
  · rw [hinc, ← hscale]
    unfold β
    ring

theorem solution (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ : 0 < σ) (hσn : σ < (n : ℝ) ^ 2) (k : ℕ) :
    1 / Real.sqrt σ * ((1 + Real.sqrt σ / (2 * n)) ^ (k + 1) - (1 - Real.sqrt σ / (2 * n)) ^ (k + 1))
      ≤ acdmA n σ k ∧
    (1 + Real.sqrt σ / (2 * n)) ^ (k + 1) + (1 - Real.sqrt σ / (2 * n)) ^ (k + 1)
      ≤ acdmB n σ k := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let s := Real.sqrt σ
  let t := s / (2 * n)
  let p := 1 + t
  let q := 1 - t
  have hs : 0 < s := Real.sqrt_pos.mpr hσ
  have ht : 0 < t := by unfold t; positivity
  have aux : ∀ j : ℕ, 0 < acdmA n σ j ∧ 0 < acdmB n σ j ∧
      p ^ (j + 1) - q ^ (j + 1) ≤ s * acdmA n σ j ∧
      p ^ (j + 1) + q ^ (j + 1) ≤ acdmB n σ j := by
    intro j
    induction j with
    | zero =>
      change 0 < (n : ℝ)⁻¹ ∧ 0 < (2 : ℝ) ∧
        p ^ 1 - q ^ 1 ≤ s * (n : ℝ)⁻¹ ∧ p ^ 1 + q ^ 1 ≤ 2
      refine ⟨by positivity, by norm_num, le_of_eq ?_, le_of_eq ?_⟩
      · unfold p q t
        ring
      · unfold p q
        ring
    | succ j ih =>
      obtain ⟨ha, hb, h₁, h₂⟩ := ih
      obtain ⟨ha', hb', hu, hv⟩ := ab_step hn' hσ hσn j ha hb
      refine ⟨ha', hb', ?_, ?_⟩
      · calc
          p ^ (j + 1 + 1) - q ^ (j + 1 + 1) =
              (p ^ (j + 1) - q ^ (j + 1)) + t * (p ^ (j + 1) + q ^ (j + 1)) := by
                rw [pow_succ p (j + 1), pow_succ q (j + 1)]
                unfold p q
                ring
          _ ≤ _ := (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ht.le)).trans hu
      · calc
          p ^ (j + 1 + 1) + q ^ (j + 1 + 1) =
              (p ^ (j + 1) + q ^ (j + 1)) + t * (p ^ (j + 1) - q ^ (j + 1)) := by
                rw [pow_succ p (j + 1), pow_succ q (j + 1)]
                unfold p q
                ring
          _ ≤ _ := (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ ht.le)).trans hv
  obtain ⟨_, _, h₁, h₂⟩ := aux k
  refine ⟨?_, h₂⟩
  rw [one_div, inv_mul_le_iff₀ hs]
  exact h₁
