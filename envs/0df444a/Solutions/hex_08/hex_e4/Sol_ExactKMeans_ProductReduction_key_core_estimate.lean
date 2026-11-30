-- Prove2me | solution 1 for ExactKMeans.ProductReduction.key_core_estimate
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-29T10:36:14.911481+00:00
-- url     : https://prove2.me/submissions/999021bf-c951-416e-8be4-666742e2a235

import Definitions.hex_9c.hex_ab.Def_ExactKMeans_ProductReduction_Selector

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

/-! Pure-real a-priori estimate for the reduced distinct-selector key system (Lemma 17). -/

namespace KMeansL17Core

lemma prod_le {s U ε G W : ℝ} (hs : |s| ≤ ε) (hU : |U| ≤ G * W) :
    |s * U| ≤ ε * G * W := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul hs hU (abs_nonneg _) ((abs_nonneg _).trans hs)

lemma inv_c {c ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : 1 - ε ^ 2 / 2 ≤ c) :
    1 ≤ c * (1 + ε ^ 2) := by
  have h4 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε hε1 (by norm_num)
  have h2 : 0 ≤ ε ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 1 + ε ^ 2)
  linarith

lemma c_half {c ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : 1 - ε ^ 2 / 2 ≤ c) : 1 / 2 ≤ c := by
  have : ε ^ 2 ≤ 1 := pow_le_one₀ hε hε1
  linarith

/-- `|q| ≤ (|A| + B) / (c sb)` style bound, with `1 ≤ c (1+ε²)`. -/
lemma div_bound {c sb q A : ℝ} {ε : ℝ} (hsb : 1 ≤ sb) (hc : 1 ≤ c * (1 + ε ^ 2)) (hc0 : 0 < c)
    (h : c * sb * q = A) : |q| ≤ (1 + ε ^ 2) * |A| / sb := by
  have hsb0 : 0 < sb := by linarith
  have hq : q = A / (c * sb) := by field_simp; linarith
  rw [hq, abs_div, abs_of_pos (mul_pos hc0 hsb0), div_le_div_iff₀ (mul_pos hc0 hsb0) hsb0]
  have := mul_le_mul_of_nonneg_left hc (mul_nonneg (abs_nonneg A) hsb0.le)
  linarith

section core
variable {sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂ : ℝ}

structure Hyp (sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂ : ℝ) : Prop where
  hsb : 1 ≤ sb
  hΔ : 1 ≤ Δ
  hT : 0 ≤ T
  hcβ0 : 0 ≤ cβ
  hcβ1 : cβ ≤ 1
  hr0 : 0 ≤ r
  hr : r * sb ≤ 101 / 100
  hε0 : 0 ≤ ε
  hεκ : ε ≤ κ
  hκ : κ ≤ 1 / 10 ^ 4
  hs₁ : |s₁| ≤ ε
  hs₂ : |s₂| ≤ ε
  hc₁ : 1 - ε ^ 2 / 2 ≤ c₁
  hc₂ : 1 - ε ^ 2 / 2 ≤ c₂
  hc₁' : c₁ ≤ 1
  hc₂' : c₂ ≤ 1
  hG : 0 ≤ G
  hHs : 0 ≤ Hs
  hk1 : ε * G ≤ κ
  hk2 : r * Hs * (ε * G) ≤ κ
  hk3 : r * Hs * ε ^ 2 ≤ κ
  hU₁ : |U₁| ≤ G * (2 * (|q₁| + |q₂| + |ω|) + T)
  hU₂ : |U₂| ≤ G * (2 * (|q₁| + |q₂| + |ω|) + T)
  hM : |M| ≤ 2 * Hs * |q₁ - q₂ - cβ * T|
  E1 : c₁ * sb * q₁ - s₁ * U₁ = δ₁
  E2 : c₂ * sb * q₂ - s₂ * U₂ = δ₂ - sb * cβ * T
  E4 : 4 * Δ * ω = -r * (M + ((c₁ - 1) * U₁ + s₁ * sb * q₁ + (c₂ - 1) * U₂ + s₂ * sb * q₂) / sb)

variable (h : Hyp sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂)
include h

lemma W_nonneg : 0 ≤ 2 * (|q₁| + |q₂| + |ω|) + T := by
  have := h.hT; positivity

lemma sU₁ : |s₁ * U₁| ≤ κ * (2 * (|q₁| + |q₂| + |ω|) + T) :=
  (prod_le h.hs₁ h.hU₁).trans (mul_le_mul_of_nonneg_right h.hk1 (W_nonneg h))
lemma sU₂ : |s₂ * U₂| ≤ κ * (2 * (|q₁| + |q₂| + |ω|) + T) :=
  (prod_le h.hs₂ h.hU₂).trans (mul_le_mul_of_nonneg_right h.hk1 (W_nonneg h))

lemma κ0 : 0 ≤ κ := h.hε0.trans h.hεκ

lemma ε1 : ε ≤ 1 := by have := h.hεκ; have := h.hκ; linarith

lemma C3 : |q₁| ≤ 2 * (|δ₁| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) := by
  have hc := c_half h.hε0 (ε1 h) h.hc₁
  have hsb := h.hsb
  have e : c₁ * sb * q₁ = δ₁ + s₁ * U₁ := by linarith [h.E1]
  have h1 : c₁ * sb * |q₁| ≤ |δ₁| + |s₁ * U₁| := by
    have : |c₁ * sb * q₁| = c₁ * sb * |q₁| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < c₁ * sb)]
    rw [← this, e]; exact abs_add_le _ _
  have h2 : |q₁| ≤ c₁ * sb * |q₁| * 2 := by
    have : 1 ≤ c₁ * sb * 2 := by nlinarith only [hc, hsb]
    nlinarith only [this, abs_nonneg q₁]
  have := sU₁ h
  linarith

lemma C4 : |q₂| ≤ T * (1 + ε ^ 2) + 2 * (|δ₂| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) := by
  have hc := c_half h.hε0 (ε1 h) h.hc₂
  have hci := inv_c h.hε0 (ε1 h) h.hc₂
  have hsb := h.hsb
  have hT := h.hT
  have e : c₂ * sb * q₂ = δ₂ + s₂ * U₂ - sb * cβ * T := by linarith [h.E2]
  have hcb : sb * cβ * T ≤ sb * T := by
    have : 0 ≤ sb * T := by positivity
    have := mul_le_mul_of_nonneg_left h.hcβ1 this
    linarith
  have hcb0 : 0 ≤ sb * cβ * T := by have := h.hcβ0; positivity
  have h1 : c₂ * sb * |q₂| ≤ |δ₂| + |s₂ * U₂| + sb * T := by
    have : |c₂ * sb * q₂| = c₂ * sb * |q₂| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < c₂ * sb)]
    rw [← this, e]
    calc |δ₂ + s₂ * U₂ - sb * cβ * T| ≤ |δ₂ + s₂ * U₂| + |sb * cβ * T| := abs_sub _ _
      _ ≤ |δ₂| + |s₂ * U₂| + sb * T := by
        rw [abs_of_nonneg hcb0]; linarith [abs_add_le δ₂ (s₂ * U₂)]
  have hsU := sU₂ h
  set K := |δ₂| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (mul_nonneg (κ0 h) (W_nonneg h))
  have h3 : c₂ * sb * |q₂| ≤ c₂ * sb * (T * (1 + ε ^ 2) + 2 * K) := by
    have : sb * T ≤ c₂ * sb * (T * (1 + ε ^ 2)) := by
      have : sb * T * 1 ≤ sb * T * (c₂ * (1 + ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
      linarith
    have : K ≤ c₂ * sb * (2 * K) := by
      have : 1 ≤ c₂ * sb * 2 := by nlinarith only [hc, hsb]
      nlinarith only [this, hK]
    linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

lemma A_bound₁ : |δ₁ + s₁ * U₁| ≤ |δ₁| + ε * G * (2 * (|q₁| + |q₂| + |ω|) + T) :=
  (abs_add_le _ _).trans (by linarith [prod_le h.hs₁ h.hU₁])
lemma A_bound₂ : |δ₂ + s₂ * U₂| ≤ |δ₂| + ε * G * (2 * (|q₁| + |q₂| + |ω|) + T) :=
  (abs_add_le _ _).trans (by linarith [prod_le h.hs₂ h.hU₂])

lemma C5 : |q₁ - q₂ - cβ * T| ≤
    (1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * (2 * (|q₁| + |q₂| + |ω|) + T))) / sb + T * ε ^ 2 := by
  have hsb := h.hsb
  have hsb0 : 0 < sb := by linarith
  have hc1 := c_half h.hε0 (ε1 h) h.hc₁
  have hc2 := c_half h.hε0 (ε1 h) h.hc₂
  have hq1 := div_bound hsb (inv_c h.hε0 (ε1 h) h.hc₁) (by linarith) (show c₁ * sb * q₁ = δ₁ + s₁ * U₁ by linarith [h.E1])
  have hq2 := div_bound hsb (inv_c h.hε0 (ε1 h) h.hc₂) (by linarith)
    (show c₂ * sb * (q₂ + cβ * T) = (δ₂ + s₂ * U₂) + sb * cβ * T * (c₂ - 1) by linarith [h.E2])
  have hA1 := A_bound₁ h
  have hA2 := A_bound₂ h
  have hextra : |sb * cβ * T * (c₂ - 1)| ≤ sb * T * (ε ^ 2 / 2) := by
    rw [abs_mul, abs_of_nonneg (by have := h.hcβ0; have := h.hT; positivity : 0 ≤ sb * cβ * T),
      abs_of_nonpos (by linarith [h.hc₂'])]
    have h1 : sb * cβ * T ≤ sb * T := by
      have : 0 ≤ sb * T := by have := h.hT; positivity
      have := mul_le_mul_of_nonneg_left h.hcβ1 this
      linarith
    have h2 : -(c₂ - 1) ≤ ε ^ 2 / 2 := by linarith [h.hc₂]
    exact mul_le_mul h1 h2 (by linarith [h.hc₂']) (by have := h.hT; positivity)
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ h.hε0 (ε1 h)
  have hsplit : |q₁ - q₂ - cβ * T| ≤ |q₁| + |q₂ + cβ * T| := by
    have : q₁ - q₂ - cβ * T = q₁ - (q₂ + cβ * T) := by ring
    rw [this]; exact abs_sub _ _
  have h3 : |(δ₂ + s₂ * U₂) + sb * cβ * T * (c₂ - 1)| ≤
      |δ₂| + ε * G * (2 * (|q₁| + |q₂| + |ω|) + T) + sb * T * (ε ^ 2 / 2) :=
    (abs_add_le _ _).trans (by linarith)
  have h4 : (1 + ε ^ 2) * |(δ₂ + s₂ * U₂) + sb * cβ * T * (c₂ - 1)| / sb ≤
      (1 + ε ^ 2) * (|δ₂| + ε * G * (2 * (|q₁| + |q₂| + |ω|) + T)) / sb + T * ε ^ 2 := by
    rw [div_le_iff₀ hsb0]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + ε ^ 2)
    have : ((1 + ε ^ 2) * (|δ₂| + ε * G * (2 * (|q₁| + |q₂| + |ω|) + T)) / sb + T * ε ^ 2) * sb =
        (1 + ε ^ 2) * (|δ₂| + ε * G * (2 * (|q₁| + |q₂| + |ω|) + T)) + T * ε ^ 2 * sb := by
      field_simp
    rw [this]
    have h6 : (1 + ε ^ 2) * (sb * T * (ε ^ 2 / 2)) ≤ T * ε ^ 2 * sb := by
      have : 0 ≤ sb * T * ε ^ 2 := by have := h.hT; positivity
      have := mul_le_mul_of_nonneg_left hε2 this
      linarith
    linarith
  have h7 : (1 + ε ^ 2) * |δ₁ + s₁ * U₁| / sb ≤
      (1 + ε ^ 2) * (|δ₁| + ε * G * (2 * (|q₁| + |q₂| + |ω|) + T)) / sb := by
    gcongr
  have : (1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * (2 * (|q₁| + |q₂| + |ω|) + T))) / sb =
      (1 + ε ^ 2) * (|δ₁| + ε * G * (2 * (|q₁| + |q₂| + |ω|) + T)) / sb +
      (1 + ε ^ 2) * (|δ₂| + ε * G * (2 * (|q₁| + |q₂| + |ω|) + T)) / sb := by ring
  rw [this]
  linarith

lemma R_bound : r * |((c₁ - 1) * U₁ + s₁ * sb * q₁ + (c₂ - 1) * U₂ + s₂ * sb * q₂)| / sb ≤
    κ * (2 * (|q₁| + |q₂| + |ω|) + T) := by
  set W := 2 * (|q₁| + |q₂| + |ω|) + T with hW
  have hW0 : 0 ≤ W := W_nonneg h
  have hsb := h.hsb
  have hsb0 : 0 < sb := by linarith
  have hε0 := h.hε0
  have hκ0 := κ0 h
  have hr1 : r ≤ 101 / 100 := by nlinarith only [h.hr, h.hr0, h.hsb]
  have hr0 := h.hr0
  have hG0 := h.hG
  have g1 : |(c₁ - 1) * U₁| ≤ ε ^ 2 / 2 * (G * W) := by
    rw [abs_mul, abs_of_nonpos (by linarith [h.hc₁'])]
    exact mul_le_mul (by linarith [h.hc₁]) h.hU₁ (abs_nonneg _) (by positivity)
  have g2 : |(c₂ - 1) * U₂| ≤ ε ^ 2 / 2 * (G * W) := by
    rw [abs_mul, abs_of_nonpos (by linarith [h.hc₂'])]
    exact mul_le_mul (by linarith [h.hc₂]) h.hU₂ (abs_nonneg _) (by positivity)
  have g3 : |s₁ * sb * q₁| ≤ ε * sb * |q₁| := by
    rw [abs_mul, abs_mul, abs_of_pos hsb0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.hs₁ hsb0.le) (abs_nonneg _)
  have g4 : |s₂ * sb * q₂| ≤ ε * sb * |q₂| := by
    rw [abs_mul, abs_mul, abs_of_pos hsb0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.hs₂ hsb0.le) (abs_nonneg _)
  have hR : |((c₁ - 1) * U₁ + s₁ * sb * q₁ + (c₂ - 1) * U₂ + s₂ * sb * q₂)| ≤
      ε * (ε * G) * W + sb * (ε * (|q₁| + |q₂|)) := by
    have := abs_add_le ((c₁ - 1) * U₁ + s₁ * sb * q₁ + (c₂ - 1) * U₂) (s₂ * sb * q₂)
    have := abs_add_le ((c₁ - 1) * U₁ + s₁ * sb * q₁) ((c₂ - 1) * U₂)
    have := abs_add_le ((c₁ - 1) * U₁) (s₁ * sb * q₁)
    linarith
  have hR0 : 0 ≤ ε * (ε * G) * W := by positivity
  have e1 : r * (ε * (ε * G) * W + sb * (ε * (|q₁| + |q₂|))) / sb =
      (r / sb) * (ε * (ε * G) * W) + r * ε * (|q₁| + |q₂|) := by field_simp
  have k1 : (r / sb) * (ε * (ε * G) * W) ≤ 101 / 100 * (κ * κ * W) := by
    apply mul_le_mul _ _ hR0 (by norm_num)
    · rw [div_le_iff₀ hsb0]; linarith
    · exact mul_le_mul_of_nonneg_right (mul_le_mul h.hεκ h.hk1 (by positivity) hκ0) hW0
  have k2 : r * ε * (|q₁| + |q₂|) ≤ (101 / 100 * κ) * (|q₁| + |q₂|) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hr1 h.hεκ hε0 (by norm_num)) (by positivity)
  have k3 : κ * κ * W ≤ (1 / 10 ^ 4) * κ * W := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.hκ hκ0) hW0
    linarith
  have k4 : κ * (|q₁| + |q₂|) ≤ κ * (W / 2) := by
    apply mul_le_mul_of_nonneg_left _ hκ0
    have := abs_nonneg ω; have := h.hT; rw [hW]; linarith
  calc r * |((c₁ - 1) * U₁ + s₁ * sb * q₁ + (c₂ - 1) * U₂ + s₂ * sb * q₂)| / sb
      ≤ r * (ε * (ε * G) * W + sb * (ε * (|q₁| + |q₂|))) / sb := by gcongr
    _ = (r / sb) * (ε * (ε * G) * W) + r * ε * (|q₁| + |q₂|) := e1
    _ ≤ κ * W := by
        have : 101 / 100 * κ * (|q₁| + |q₂|) = 101 / 100 * (κ * (|q₁| + |q₂|)) := by ring
        have : 0 ≤ κ * W := mul_nonneg hκ0 hW0
        linarith

lemma C2 : |ω| ≤ r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / (2 * Δ * sb) +
    3 * κ * (2 * (|q₁| + |q₂| + |ω|) + T) := by
  set W := 2 * (|q₁| + |q₂| + |ω|) + T with hW
  have hW0 : 0 ≤ W := W_nonneg h
  have hsb := h.hsb
  have hsb0 : 0 < sb := by linarith
  have hΔ := h.hΔ
  have hε0 := h.hε0
  have hκ0 := κ0 h
  have hX0 : 0 ≤ r * Hs := mul_nonneg h.hr0 h.hHs
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0 (ε1 h)
  -- 4Δ|ω| ≤ r|M| + r|R|/sb
  have f1 : 4 * Δ * |ω| ≤ r * |M| + r * |((c₁ - 1) * U₁ + s₁ * sb * q₁ + (c₂ - 1) * U₂ + s₂ * sb * q₂)| / sb := by
    have : |4 * Δ * ω| = 4 * Δ * |ω| := by rw [abs_mul, abs_of_pos (by linarith)]
    rw [← this, h.E4, abs_mul, abs_neg, abs_of_nonneg h.hr0, mul_div_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ h.hr0
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hsb0]
  have f2 : r * |M| ≤ r * Hs * 2 * ((1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * W)) / sb + T * ε ^ 2) := by
    have := mul_le_mul_of_nonneg_left (h.hM.trans (mul_le_mul_of_nonneg_left (C5 h) (by have := h.hHs; positivity))) h.hr0
    linarith
  have e2 : r * Hs * 2 * ((1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * W)) / sb + T * ε ^ 2) =
      2 * (r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / sb) + 4 * ((1 + ε ^ 2) / sb) * (r * Hs * (ε * G) * W) +
      2 * (r * Hs * ε ^ 2) * T := by
    field_simp; ring
  have k1 : ((1 + ε ^ 2) / sb) * (r * Hs * (ε * G) * W) ≤ 2 * (κ * W) := by
    apply mul_le_mul _ (mul_le_mul_of_nonneg_right h.hk2 hW0) (by
      have := h.hk1; have : 0 ≤ ε * G := mul_nonneg hε0 h.hG; positivity) (by norm_num)
    rw [div_le_iff₀ hsb0]; linarith
  have k2 : (r * Hs * ε ^ 2) * T ≤ κ * W :=
    mul_le_mul h.hk3 (by have := abs_nonneg q₁; have := abs_nonneg q₂; have := abs_nonneg ω; rw [hW]; linarith) h.hT hκ0
  have f3 := R_bound h
  have hmain : 4 * Δ * |ω| ≤ 2 * (r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / sb) + 11 * (κ * W) := by
    rw [e2] at f2; linarith
  have : r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / (2 * Δ * sb) =
      (2 * (r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / sb)) / (4 * Δ) := by field_simp; ring
  rw [this]
  have hκW : 0 ≤ κ * W := mul_nonneg hκ0 hW0
  have h4 : 11 * (κ * W) / (4 * Δ) ≤ 3 * κ * W := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hΔ hκW
    linarith
  calc |ω| = 4 * Δ * |ω| / (4 * Δ) := by field_simp
    _ ≤ (2 * (r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / sb) + 11 * (κ * W)) / (4 * Δ) := by
        gcongr
    _ ≤ _ := by rw [add_div]; linarith

lemma C1 : |q₁| + |q₂| + |ω| ≤ 3 * T + (4 + 2 * (r * Hs)) * (|δ₁| + |δ₂|) := by
  have c3 := C3 h
  have c4 := C4 h
  have c2 := C2 h
  set S := |q₁| + |q₂| + |ω| with hS
  have hsb := h.hsb
  have hΔ := h.hΔ
  have hκ := h.hκ
  have hκ0 := κ0 h
  have hT := h.hT
  have hδ : 0 ≤ |δ₁| + |δ₂| := by positivity
  have hX0 : 0 ≤ r * Hs := mul_nonneg h.hr0 h.hHs
  have hε2 : ε ^ 2 ≤ 1 / 10 ^ 8 := by
    have := h.hεκ; have := h.hε0
    have : ε ≤ 1 / 10 ^ 4 := by linarith
    calc ε ^ 2 ≤ (1 / 10 ^ 4) ^ 2 := pow_le_pow_left₀ h.hε0 this 2
      _ = 1 / 10 ^ 8 := by norm_num
  have hmain : r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / (2 * Δ * sb) ≤ r * Hs * (|δ₁| + |δ₂|) := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ r * Hs * (|δ₁| + |δ₂|) := mul_nonneg hX0 hδ
    have hΔs : 1 ≤ Δ * sb := by nlinarith only [hΔ, hsb]
    have : (1 + ε ^ 2) ≤ 2 * Δ * sb := by
      have : ε ^ 2 ≤ 1 := by linarith
      linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hX0 hδ)
    linarith
  have hS0 : 0 ≤ S := by positivity
  have hκS : κ * S ≤ 1 / 10 ^ 4 * S := mul_le_mul_of_nonneg_right hκ hS0
  have hκT : κ * T ≤ 1 / 10 ^ 4 * T := mul_le_mul_of_nonneg_right hκ hT
  have hεT : T * ε ^ 2 ≤ T * (1 / 10 ^ 8) := mul_le_mul_of_nonneg_left hε2 hT
  have hsum : S ≤ T * (1 + ε ^ 2) + 2 * (|δ₁| + |δ₂|) + r * Hs * (|δ₁| + |δ₂|) +
      7 * (κ * (2 * S + T)) := by
    linarith
  have := mul_nonneg hX0 hδ
  linarith

end core
end KMeansL17Core

theorem solution (sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂ : ℝ)
    (hsb : 1 ≤ sb) (hΔ : 1 ≤ Δ) (hT : 0 ≤ T) (hcβ0 : 0 ≤ cβ) (hcβ1 : cβ ≤ 1)
    (hr0 : 0 ≤ r) (hr : r * sb ≤ 101 / 100) (hε0 : 0 ≤ ε) (hεκ : ε ≤ κ) (hκ : κ ≤ 1 / 10 ^ 4)
    (hs₁ : |s₁| ≤ ε) (hs₂ : |s₂| ≤ ε) (hc₁ : 1 - ε ^ 2 / 2 ≤ c₁) (hc₂ : 1 - ε ^ 2 / 2 ≤ c₂)
    (hc₁' : c₁ ≤ 1) (hc₂' : c₂ ≤ 1) (hG : 0 ≤ G) (hHs : 0 ≤ Hs)
    (hk1 : ε * G ≤ κ) (hk2 : r * Hs * (ε * G) ≤ κ) (hk3 : r * Hs * ε ^ 2 ≤ κ)
    (hU₁ : |U₁| ≤ G * (2 * (|q₁| + |q₂| + |ω|) + T))
    (hU₂ : |U₂| ≤ G * (2 * (|q₁| + |q₂| + |ω|) + T))
    (hM : |M| ≤ 2 * Hs * |q₁ - q₂ - cβ * T|)
    (E1 : c₁ * sb * q₁ - s₁ * U₁ = δ₁)
    (E2 : c₂ * sb * q₂ - s₂ * U₂ = δ₂ - sb * cβ * T)
    (E4 : 4 * Δ * ω = -r * (M + ((c₁ - 1) * U₁ + s₁ * sb * q₁ + (c₂ - 1) * U₂ + s₂ * sb * q₂) / sb)) :
    |q₁| + |q₂| + |ω| ≤ 3 * T + (4 + 2 * (r * Hs)) * (|δ₁| + |δ₂|) ∧
    |ω| ≤ r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / (2 * Δ * sb) +
      3 * κ * (2 * (|q₁| + |q₂| + |ω|) + T) ∧
    |q₁| ≤ 2 * (|δ₁| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₂| ≤ T * (1 + ε ^ 2) + 2 * (|δ₂| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₁ - q₂ - cβ * T| ≤
      (1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * (2 * (|q₁| + |q₂| + |ω|) + T))) / sb + T * ε ^ 2 := by
  have h : KMeansL17Core.Hyp sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂ :=
    ⟨hsb, hΔ, hT, hcβ0, hcβ1, hr0, hr, hε0, hεκ, hκ, hs₁, hs₂, hc₁, hc₂, hc₁', hc₂', hG, hHs,
      hk1, hk2, hk3, hU₁, hU₂, hM, E1, E2, E4⟩
  exact ⟨KMeansL17Core.C1 h, KMeansL17Core.C2 h, KMeansL17Core.C3 h, KMeansL17Core.C4 h,
    KMeansL17Core.C5 h⟩
