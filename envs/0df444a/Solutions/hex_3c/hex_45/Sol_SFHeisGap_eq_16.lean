-- Prove2me | solution 1 for SFHeisGap.eq_16
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:30:09.690461+00:00
-- url     : https://prove2.me/submissions/c37f911a-5dbf-4dd8-92d8-5d2193adb109

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

open Matrix
open scoped ComplexOrder
open SFHeisGap

/-- **Eq. (16)**: for `g` holomorphic on the open polydisk of radius `r` and `0 < s < t < r`,
`diam g(closed 𝔻^n_s) ≤ (s / t) * diam g(closed 𝔻^n_t)`.

For `z, z'` in the closed polydisk of radius `s`, the Schwarz lemma is applied to the one-variable
function `F ζ = g (ζ • z) - g (ζ • z')` on the disk `‖ζ‖ < t / s`, and evaluated at `ζ = 1`. -/
theorem solution {n : ℕ} (r : ℝ) (g : (Fin n → ℂ) → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (htr : t < r) :
    Metric.diam (g '' Metric.closedBall 0 s) ≤ s / t * Metric.diam (g '' Metric.closedBall 0 t) := by
  have ht : 0 < t := hs.trans hst
  -- Step 1. The closed polydisk of radius `t` is compact and lies in the open polydisk of
  -- radius `r`, where `g` is continuous; so its image is compact, hence bounded.
  have hbdd : Bornology.IsBounded (g '' Metric.closedBall 0 t) :=
    ((isCompact_closedBall (0 : Fin n → ℂ) t).image_of_continuousOn
      (hg.continuousOn.mono (Metric.closedBall_subset_ball htr))).isBounded
  set Δ : ℝ := Metric.diam (g '' Metric.closedBall 0 t)
  have hΔ0 : 0 ≤ Δ := Metric.diam_nonneg
  -- It suffices to bound the distance between two arbitrary points `g z`, `g z'` of the image.
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg (div_nonneg hs.le ht.le) hΔ0) ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz hz'
  -- Step 2. If `‖w‖ ≤ s` and `‖ζ‖ < t / s`, then `‖ζ • w‖ = ‖ζ‖ * ‖w‖ ≤ ‖ζ‖ * s < t`.
  have hball : ∀ w : Fin n → ℂ, ‖w‖ ≤ s → ∀ ζ ∈ Metric.ball (0 : ℂ) (t / s),
      ζ • w ∈ Metric.ball (0 : Fin n → ℂ) t := by
    intro w hw ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
    rw [norm_smul]
    calc ‖ζ‖ * ‖w‖ ≤ ‖ζ‖ * s := mul_le_mul_of_nonneg_left hw (norm_nonneg ζ)
      _ < t / s * s := mul_lt_mul_of_pos_right hζ hs
      _ = t := div_mul_cancel₀ t hs.ne'
  -- Hence `ζ ↦ g (ζ • w)` is holomorphic on the disk `‖ζ‖ < t / s`.
  have hslice : ∀ w : Fin n → ℂ, ‖w‖ ≤ s →
      DifferentiableOn ℂ (fun ζ : ℂ => g (ζ • w)) (Metric.ball 0 (t / s)) := by
    intro w hw
    refine hg.comp (differentiable_id.smul_const w).differentiableOn ?_
    intro ζ hζ
    exact Metric.ball_subset_ball htr.le (hball w hw ζ hζ)
  -- The slice function `F ζ = g (ζ • z) - g (ζ • z')`, with `F 0 = 0` and `F 1 = g z - g z'`.
  let F : ℂ → ℂ := fun ζ => g (ζ • z) - g (ζ • z')
  have hF0 : F 0 = 0 := by simp only [F, zero_smul, sub_self]
  have hF1 : F 1 = g z - g z' := by simp only [F, one_smul]
  have hd : DifferentiableOn ℂ F (Metric.ball 0 (t / s)) := (hslice z hz).sub (hslice z' hz')
  -- `F` maps the disk `‖ζ‖ < t / s` into the closed disk of radius `Δ` about `F 0 = 0`,
  -- because `ζ • z` and `ζ • z'` both lie in the closed polydisk of radius `t`.
  have hmaps : Set.MapsTo F (Metric.ball 0 (t / s)) (Metric.closedBall (F 0) Δ) := by
    intro ζ hζ
    rw [hF0, Metric.mem_closedBall, dist_zero_right]
    change ‖g (ζ • z) - g (ζ • z')‖ ≤ Δ
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hbdd
      (Set.mem_image_of_mem g (Metric.ball_subset_closedBall (hball z hz ζ hζ)))
      (Set.mem_image_of_mem g (Metric.ball_subset_closedBall (hball z' hz' ζ hζ)))
  -- The point `ζ = 1` lies in that disk since `s < t`.
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (t / s) := by
    rw [Metric.mem_ball, dist_zero_right, norm_one, one_lt_div hs]
    exact hst
  -- Step 3. The Schwarz lemma at `ζ = 1`.
  have key : dist (F 1) (F 0) ≤ Δ / (t / s) * dist (1 : ℂ) 0 :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps h1mem
  rw [hF0, hF1, dist_zero_right, dist_zero_right, norm_one, mul_one, ← dist_eq_norm,
    div_div_eq_mul_div] at key
  calc dist (g z) (g z') ≤ Δ * s / t := key
    _ = s / t * Δ := by ring
