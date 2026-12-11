-- Prove2me | solution 1 for Mata2024.Bridges.discountStieltjesCashUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:43:43.150833+00:00
-- url     : https://prove2.me/submissions/73b45d36-0784-45e8-89c9-954b0f636b2f

import Theorems.hex_8e.hex_36.Thm_Mata2024_Bridges_discountStieltjes
import Theorems.hex_31.hex_98.Thm_Mata2024_Bridges_discountTailIdentity
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution (k : ℝ → ℝ) (hk : Measurable k) (hloc : LocallyIntegrable k volume)
    (a b x : ℝ) (ha : 0 < a) (hkB : ∀ t, a ≤ k t ∧ k t ≤ b) (hx : 0 ≤ x)
    (L B R : ℝ≥0 → ℝ)
    (hLm : Monotone L) (hL0 : 0 ≤ L 0) (hLr : ∀ t, ContinuousWithinAt L (Ici t) t)
    (hBm : Monotone B) (hB0 : 0 ≤ B 0) (hBr : ∀ t, ContinuousWithinAt B (Ici t) t)
    (hRm : Monotone R) (hR0 : 0 ≤ R 0) (hRr : ∀ t, ContinuousWithinAt R (Ici t) t)
    (hPath : ∀ t, L t ≤ x+B t+R t) :
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    let cash (A : ℝ≥0 → ℝ) := ∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure A
    cash L ≤ ENNReal.ofReal x + cash B + cash R := by
  dsimp only
  let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
  let J (u : ℝ) := ENNReal.ofReal (k u*D u)
  let cash (A : ℝ≥0 → ℝ) := ∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure A
  let radial (A : ℝ≥0 → ℝ) := ∫⁻ t in Ici (0:ℝ), J t*ENNReal.ofReal (A t.toNNReal)
  have he (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
      (hr : ∀ t, ContinuousWithinAt A (Ici t) t) : cash A = radial A :=
    Mata2024.Bridges.discountStieltjes k hk hloc a b ha hkB A hm h0 hr
  have hCons : (∫⁻ t in Ici (0:ℝ), J t) = 1 := by
    have H := Mata2024.Bridges.discountTailIdentity k hk a b ha hkB 0 le_rfl
    change IntegrableOn (fun t => k t*D t) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ),k t*D t) = D 0 at H
    unfold J
    rw [← restrict_Ioi_eq_restrict_Ici,← ofReal_integral_eq_lintegral_ofReal H.1,H.2]
    · simp [D]
    · exact ae_of_all _ (fun t => mul_nonneg (ha.le.trans (hkB t).1) (Real.exp_nonneg _))
  have hMeasure : Measurable J :=
    ENNReal.measurable_ofReal.comp (hk.mul (Real.continuous_exp.measurable.comp
      ((intervalIntegral.continuous_primitive
        (fun s t => intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc))
        0).neg.measurable)))
  have hMea (A : ℝ≥0→ℝ) (hm : Monotone A) : Measurable (fun t : ℝ => J t*ENNReal.ofReal (A t.toNNReal)) :=
    hMeasure.mul (ENNReal.measurable_ofReal.comp (hm.measurable.comp measurable_real_toNNReal))
  change cash L ≤ ENNReal.ofReal x + cash B + cash R
  rw [he L hLm hL0 hLr,he B hBm hB0 hBr,he R hRm hR0 hRr]
  calc
    _ ≤ ∫⁻ t in Ici (0:ℝ), (J t*ENNReal.ofReal x+J t*ENNReal.ofReal (B t.toNNReal))+J t*ENNReal.ofReal (R t.toNNReal) := by
      apply lintegral_mono
      intro t
      change J t*ENNReal.ofReal (L t.toNNReal) ≤ _
      have hb₀ : 0 ≤ B t.toNNReal := hB0.trans (hBm bot_le)
      have hr₀ : 0 ≤ R t.toNNReal := hR0.trans (hRm bot_le)
      have H := ENNReal.ofReal_le_ofReal (hPath t.toNNReal)
      rw [ENNReal.ofReal_add (add_nonneg hx hb₀) hr₀,ENNReal.ofReal_add hx hb₀] at H
      calc
        _ ≤ J t * (ENNReal.ofReal x + ENNReal.ofReal (B t.toNNReal) + ENNReal.ofReal (R t.toNNReal)) :=
          by exact mul_le_mul_of_nonneg_left H bot_le
        _ = _ := by simp only [mul_add]
    _ = _ := by
      let μ := volume.restrict (Ici (0:ℝ))
      have Hj := lintegral_add_left (μ := μ) ((hMeasure.mul_const (ENNReal.ofReal x)).add (hMea B hBm))
        (fun t => J t*ENNReal.ofReal (R t.toNNReal))
      have Hb := lintegral_add_left (μ := μ) (hMeasure.mul_const (ENNReal.ofReal x))
        (fun t => J t*ENNReal.ofReal (B t.toNNReal))
      simp only [Pi.add_apply] at Hj
      rw [Hj,Hb,lintegral_mul_const'' _ hMeasure.aemeasurable,hCons,one_mul]
