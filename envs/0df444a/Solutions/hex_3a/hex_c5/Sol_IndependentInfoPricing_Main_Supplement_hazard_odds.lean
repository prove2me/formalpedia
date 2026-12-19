-- Prove2me | solution 1 for IndependentInfoPricing.Main.Supplement.hazard_odds
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:51.640593+00:00
-- url     : https://prove2.me/submissions/c51da611-27a1-46a6-8854-2666a4f76dc5

import Definitions.hex_a3.hex_e2.Def_IndependentInfoPricing_Main_Supplement_Regularity

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main IndependentInfoPricing.Main.Supplement

variable {D : Measure ℝ} {f : ℝ → ℝ≥0∞}

private lemma hazard_lt_one (hD : MagnitudeScope D f) {t : ℝ}
    (ht : t ∈ interior (lawSupport D)) (ht0 : 0 < t) :
    0 < reverseVirtual D f t ↔ eta D f t < 1 := by
  have := hD.2.1.1
  obtain ⟨hft, hfp⟩ := hD.2.1.2.2.2.2.1 t ht
  have hf := ENNReal.toReal_pos hfp.ne' hft
  have hn : ENNReal.ofReal t * f t ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr ht0).ne' hfp.ne'
  have hfin : ENNReal.ofReal t * f t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hft
  rw [eta, if_pos ht, pointEta, ENNReal.div_lt_iff (.inr hn) (.inl (measure_ne_top D _)),
    one_mul, ← ENNReal.toReal_lt_toReal hfin (measure_ne_top D _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht0.le, reverseVirtual, virtualValue, survival, neg_pos,
    sub_neg, lt_div_iff₀ hf]

private lemma odds_identity (hD : MagnitudeScope D f) {t : ℝ}
    (ht : t ∈ interior (lawSupport D)) (ht0 : 0 < t) (hc : 0 < reverseVirtual D f t) :
    hazardOdds D f t / t = 1 / reverseVirtual D f t := by
  obtain ⟨hft, hfp⟩ := hD.2.1.2.2.2.2.1 t ht
  have hf := ENNReal.toReal_pos hfp.ne' hft
  have he := (hazard_lt_one hD ht ht0).mp hc
  have he' : 0 < 1 - etaReal D f t := by
    rw [sub_pos, etaReal, ← ENNReal.toReal_one, ENNReal.toReal_lt_toReal (he.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top]
    exact he
  have hs : 0 < survival D t := by
    rw [reverseVirtual, virtualValue, neg_pos, sub_neg, lt_div_iff₀ hf] at hc
    exact (mul_pos ht0 hf).trans hc
  have hform : etaReal D f t = t * (f t).toReal / survival D t := by
    rw [etaReal, eta, if_pos ht, pointEta, ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht0.le, survival]
  rw [hazardOdds, div_div, div_eq_div_iff (by positivity) hc.ne']
  rw [hform, reverseVirtual, virtualValue]
  field_simp
  ring

theorem solution (D : Measure ℝ) (f : ℝ → ℝ≥0∞) (hD : MagnitudeScope D f) :
    (∀ t ∈ interior (lawSupport D), 0 < t → (0 < reverseVirtual D f t ↔ eta D f t < 1)) ∧
    ∀ J : Set ℝ, J.OrdConnected → J ⊆ interior (lawSupport D) → (∀ t ∈ J, 0 < t) →
      (∀ t ∈ J, 0 < reverseVirtual D f t) →
      (MonotoneOn (virtualValue D f) J ↔ MonotoneOn (fun t => hazardOdds D f t / t) J) ∧
      (Regular D f → MonotoneOn (fun t => hazardOdds D f t / t) J) := by
  refine ⟨fun _ ht ht0 => hazard_lt_one hD ht ht0, ?_⟩
  intro J _ hJ hp hc
  have eqv : MonotoneOn (virtualValue D f) J ↔
      MonotoneOn (fun t => hazardOdds D f t / t) J := by
    simp only [MonotoneOn]
    constructor
    · intro x a ha b hb hab
      rw [odds_identity hD (hJ ha) (hp a ha) (hc a ha),
          odds_identity hD (hJ hb) (hp b hb) (hc b hb), one_div_le_one_div (hc a ha) (hc b hb)]
      exact neg_le_neg (x ha hb hab)
    · intro x a ha b hb hab
      have h := x ha hb hab
      rw [odds_identity hD (hJ ha) (hp a ha) (hc a ha),
          odds_identity hD (hJ hb) (hp b hb) (hc b hb), one_div_le_one_div (hc a ha) (hc b hb)] at h
      exact neg_le_neg_iff.mp h
  exact ⟨eqv, fun hreg => eqv.mp (hreg.mono hJ)⟩
