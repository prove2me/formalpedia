-- Prove2me | solution 1 for LeaseModular.JointChoice.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:41.76009+00:00
-- url     : https://prove2.me/submissions/8c4bd113-0814-4dc3-bac3-8c021bd9e2a4

import Mathlib
import Definitions.hex_58.hex_9c.Def_LeaseModular_JointChoice_Setting

open LeaseModular.JointChoice

private lemma radical_bound {a b s w z u v p k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hw : 0 < w) (hz : 0 < z)
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k)
    (hzw : z ≤ 2 * w) (hp : 2 * a * s * (u * v) ≤ p * (u + v)) :
    2 * a * s * Real.sqrt (k * z / (u + v)) ≤
      (a + b) * w * Real.sqrt (k * s * p / (u * b * v * w)) := by
  have hp' : 0 < p :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hp) (by positivity)
  have hab : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow ((a + b) * w), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
  calc
    _ = 4 * a * b * (s ^ 2 * a * k / (b * (u + v))) * z := by field_simp; ring
    _ ≤ (a + b) ^ 2 * (s ^ 2 * a * k / (b * (u + v))) * (2 * w) := by gcongr
    _ = ((a + b) * w) ^ 2 *
        (k * s * (2 * a * s * (u * v) / (u + v)) / (u * b * v * w)) := by
      field_simp
    _ ≤ _ := by
      have h := (div_le_iff₀ (show 0 < u + v by positivity)).2 hp
      gcongr

theorem solution (δ₁ δ₂ γ : ℝ) (h₂ : 0 < δ₂) (h₂₁ : δ₂ < δ₁) (h₁ : δ₁ < 1)
    (hγ₀ : 0 < γ) (hγ : γ < 1) :
    CM δ₁ δ₂ γ < CI δ₁ δ₂ γ := by
  let a := 1 - δ₁
  let b := 1 - δ₂
  let s := δ₁ + δ₂
  let u := 1 - γ * δ₁
  let v := 1 - γ * δ₂
  let w := 1 + 3 * δ₁ + 4 * δ₂
  let z := 2 + 3 * δ₁ + 3 * δ₂
  let p := s - δ₁ * δ₂ * (2 + γ * (2 - δ₁)) + γ * δ₁ * δ₂ ^ 2
  have hx := h₂.trans h₂₁
  have ha : 0 < a := sub_pos.mpr h₁
  have hab : a < b := sub_lt_sub_left h₂₁ 1
  have hb := ha.trans hab
  have hs : 0 < s := add_pos hx h₂
  have hu : 0 < u := sub_pos.mpr ((mul_lt_of_lt_one_left hx hγ).trans h₁)
  have hv : 0 < v := sub_pos.mpr ((mul_lt_of_lt_one_left h₂ hγ).trans (h₂₁.trans h₁))
  have hw : 0 < w := by unfold w; positivity
  have hz : 0 < z := by unfold z; positivity
  have hzw : z ≤ 2 * w := by unfold z w; linarith
  have hp : 2 * a * s * (u * v) ≤ p * (u + v) := by
    apply sub_nonneg.mp
    have hd := sub_pos.mpr h₂₁
    calc
      0 ≤ δ₁ * (δ₁ - δ₂) * v * (u + v) + a * γ * (δ₁ - δ₂) ^ 2 := by positivity
      _ = _ := by dsimp [p, a, u, v, s]; ring
  let r := Real.sqrt ((1 - γ) * s * p / (u * b * v * w))
  let q := Real.sqrt ((1 - γ) * z / (u + v))
  have hrad : 2 * a * s * q ≤ (a + b) * w * r :=
    radical_bound ha hb hs hw hz hu hv (sub_pos.mpr hγ) hzw hp
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  unfold CM CI
  rw [show 2 - δ₁ - δ₂ = a + b by dsimp [a, b]; ring,
      show 2 - γ * (δ₁ + δ₂) = u + v by dsimp [u, v]; ring,
      show 8 * (δ₁ + δ₂) + 2 * (1 - δ₁) = 2 * w by dsimp [w]; ring]
  change a * s / (4 * s + 2 * w * r) < (a + b) / (4 * (2 + q))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hrad, mul_lt_mul_of_pos_right hab hs]
