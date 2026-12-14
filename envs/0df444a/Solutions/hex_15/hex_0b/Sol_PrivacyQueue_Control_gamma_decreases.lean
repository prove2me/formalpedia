-- Prove2me | solution 1 for PrivacyQueue.Control.gamma_decreases
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:47.359531+00:00
-- url     : https://prove2.me/submissions/175bc985-3dd2-45ab-b76b-a8128975ef5b

import Mathlib
import Definitions.hex_c8.hex_02.Def_PrivacyQueue_Control_Model

open PrivacyQueue.Control

private lemma deriv_add_recip {D : ℝ → ℝ} {x a : ℝ} (K : ℝ)
    (hd : HasDerivAt D a x) (hp : 0 < D x) :
    HasDerivAt (fun t => D t + K / D t) (a * (1 - K / D x ^ 2)) x := by
  rw [show a * (1 - K / D x ^ 2) = a + (0 * D x - K * a) / D x ^ 2 by ring]
  exact hd.fun_add ((hasDerivAt_const x K).fun_div hd hp.ne')

private lemma gam_slope_neg {x a b d : ℝ} (hx : x < 1) (ha : a ≠ 0)
    (hb : 0 < b) (hd : 0 < d) (hgap : b - d = (1 - x) * a) :
    a * (1 - b ^ 2 / d ^ 2) < 0 := by
  calc
    a * (1 - b ^ 2 / d ^ 2) = -((b - d) * a * (b + d) / d ^ 2) := by
      field_simp
      ring
    _ = -((1 - x) * a ^ 2 * (b + d) / d ^ 2) := by rw [hgap]; ring
    _ < 0 := neg_neg_of_pos (div_pos
      (mul_pos (mul_pos (sub_pos.mpr hx) (sq_pos_of_ne_zero ha)) (add_pos hb hd))
      (pow_pos hd 2))

theorem solution (P : Params) (hS : P.Standing)
    (hCritical : P.α * (1 + P.σ) ≠ 1) :
    (∀ γ : ℝ, γ ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (Gam P)
        (P.lam * (1 - P.α * (1 + P.σ)) *
          (1 - P.σ ^ 2 * (P.mu - P.α * P.lam) ^ 2 /
            (γ * P.lam * (1 - P.α * (1 + P.σ)) +
              (P.σ * P.mu - (1 - P.α) * P.lam)) ^ 2)) γ) ∧
    (∀ γ : ℝ, γ ∈ Set.Ico (0 : ℝ) 1 →
      P.lam * (1 - P.α * (1 + P.σ)) *
        (1 - P.σ ^ 2 * (P.mu - P.α * P.lam) ^ 2 /
          (γ * P.lam * (1 - P.α * (1 + P.σ)) +
            (P.σ * P.mu - (1 - P.α) * P.lam)) ^ 2) < 0) ∧
    StrictAntiOn (Gam P) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨_, hσ, _, hα, hα1, hlam, hcap, _, _⟩ := hS
  have hden : 0 < 1 + P.α * (P.σ - 1) := by
    rcases hα.eq_or_lt with heq | hpos
    · rw [← heq]; norm_num
    · linarith only [hα1, mul_pos hpos hσ]
  unfold Params.mubar at hcap
  have hload := (lt_div_iff₀ hden).mp hcap
  let a := P.lam * (1 - P.α * (1 + P.σ))
  let D := fun t : ℝ => t * P.lam * (1 - P.α * (1 + P.σ)) +
    (P.σ * P.mu - (1 - P.α) * P.lam)
  let K := P.σ ^ 2 * (P.mu - P.α * P.lam) ^ 2
  have ha : a ≠ 0 := mul_ne_zero hlam.ne' (sub_ne_zero.mpr hCritical.symm)
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D t := by
    intro t ht
    have h₀ := mul_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr hα1) hlam.le)
    have h₁ := mul_nonneg (sub_nonneg.mpr ht.2)
      (mul_nonneg (mul_nonneg hα hσ.le) hlam.le)
    dsimp [D]
    linarith only [hload, h₀, h₁]
  have hGam : Gam P = fun t => D t + K / D t := by
    funext t
    unfold Gam
    rw [show 1 - P.α - P.α * P.σ = 1 - P.α * (1 + P.σ) by ring]
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (Gam P) (a * (1 - K / D t ^ 2)) t := by
    intro t ht
    rw [hGam]
    refine deriv_add_recip K ?_ (hp t ht)
    simpa only [one_mul] using
      ((((hasDerivAt_id' t).mul_const P.lam).mul_const (1 - P.α * (1 + P.σ))).add_const
        (P.σ * P.mu - (1 - P.α) * P.lam))
  have hneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, a * (1 - K / D t ^ 2) < 0 := by
    intro t ht
    have hK : K = D 1 ^ 2 := by
      rw [show D 1 = P.σ * (P.mu - P.α * P.lam) by dsimp [D]; ring, mul_pow]
    rw [hK]
    apply gam_slope_neg ht.2 ha (hp 1 ⟨zero_le_one, le_rfl⟩) (hp t ⟨ht.1, ht.2.le⟩)
    dsimp [D, a]
    ring
  refine ⟨hder, hneg, strictAntiOn_of_deriv_neg (convex_Icc ..) ?_ ?_⟩
  · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hder t ⟨ht.1.le, ht.2.le⟩).deriv]
    exact hneg t ⟨ht.1.le, ht.2⟩
