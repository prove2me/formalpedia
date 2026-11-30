-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_shifted_frozen_terminal_dominates
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:38:35.04514+00:00
-- url     : https://prove2.me/submissions/ce49b3cf-0ed4-4fbd-90c5-b515f479c48e

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_54.hex_ad.Thm_AvramDividend_Classical_avram_p3_g2_original_closed_cash_eq_strict_plus_active_right_atom
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Compare the original stopped reward with the buffered frozen smooth reward. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕.rightCont) (hYX : Y.X = X.X)
    (x e q : ℝ) (hq : 0 ≤ q) (w g : ℝ → ℝ)
    (hg : ∀ y : ℝ, w (y-e) ≤ g y)
    (D E : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x ⊤ D) (hE : IsAdmissibleLe Y (x+e) ⊤ E)
    (τ : Ω → ℝ≥0)
    (hτ : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hτY : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime Y (x+e) E ω)
    (hEq : ∀ ω t, t ≤ τ ω → E t ω = D t ω)
    (hR : ∀ ω, rightLimit E (τ ω) ω = E (τ ω) ω)
    (hMeasure : ∀ ω, (dividendMeasure E ω).restrict (Ico 0 (τ ω : ℝ)) =
      (dividendMeasure D ω).restrict (Ico 0 (τ ω : ℝ)))
    (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) :
    ∀ ω, Real.exp (-(q*(τ ω : ℝ))) *
      w (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω then
        x+X.X (τ ω) ω-rightLimit D (τ ω) ω
        else riskProcess X x D (τ ω) ω) +
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)).toReal ≤
      Real.exp (-(q*(τ ω : ℝ))) *
        g (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime Y (x+e) E ω then
          x+e+Y.X (τ ω) ω-rightLimit E (τ ω) ω
          else riskProcess Y (x+e) E (τ ω) ω) +
      (∫⁻ t in paymentTimes (ruinTime Y (x+e) E ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure E ω)).toReal := by
  intro ω
  let s := τ ω
  let p := riskProcess X x D s ω
  let a := rightLimit D s ω-D s ω
  let d := Real.exp (-(q*(s : ℝ)))
  have hset (r : ℝ≥0∞) (hr : (s : ℝ≥0∞) ≤ r) :
      paymentTimes r ∩ Iio (s : ℝ) = Ico 0 (s : ℝ) := by
    ext t
    constructor
    · intro ht
      exact ⟨ht.1.1,ht.2⟩
    · intro ht
      have ht0 : 0 ≤ t := ht.1
      have htS : t < (s : ℝ) := ht.2
      have htlt : t.toNNReal < s := by
        exact_mod_cast (show (t.toNNReal : ℝ) < (s : ℝ) by rwa [Real.coe_toNNReal _ ht0])
      have hlt : ENNReal.ofReal t < (s : ℝ≥0∞) := by
        rw [← Real.coe_toNNReal t ht0,ENNReal.ofReal_coe_nnreal]
        exact_mod_cast htlt
      exact ⟨⟨ht0,Or.inr (hlt.trans_le hr)⟩,htS⟩
  have hDcash := avram_p3_g2_original_closed_cash_eq_strict_plus_active_right_atom
    X x ⊤ D hD ω q hq s
  have hEcash := avram_p3_g2_original_closed_cash_eq_strict_plus_active_right_atom
    Y (x+e) ⊤ E hE ω q hq s
  rw [hset _ (hτ ω)] at hDcash
  rw [hset _ (hτY ω),hMeasure ω,hR ω,sub_self,mul_zero] at hEcash
  simp only [ite_self,add_zero] at hEcash
  have hterm : x+e+Y.X s ω-rightLimit E s ω = p+e := by
    rw [hR ω,hYX,hEq ω s le_rfl]
    dsimp [p,riskProcess]
    ring
  have hterm' : riskProcess Y (x+e) E s ω = p+e := by
    unfold riskProcess
    rw [hYX,hEq ω s le_rfl]
    dsimp [p,riskProcess]
    ring
  change d * w (if s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω then
    x+X.X s ω-rightLimit D s ω else p) + _ ≤
    d * g (if s = 0 ∨ (s : ℝ≥0∞) < ruinTime Y (x+e) E ω then
    x+e+Y.X s ω-rightLimit E s ω else riskProcess Y (x+e) E s ω) + _
  rw [hterm,hterm',ite_self,hDcash,hEcash]
  have hg' : w p ≤ g (p+e) := by
    have h := hg (p+e)
    rw [show p+e-e=p by ring] at h
    exact h
  have hd : 0 ≤ d := (Real.exp_pos _).le
  by_cases hactive : s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω
  · rw [if_pos hactive,if_pos hactive]
    have hj := hjump ω s hactive
    have hpost : x+X.X s ω-rightLimit D s ω = p-a := by
      dsimp [p,a,riskProcess]
      ring
    rw [hpost]
    change a ≤ w p-w (p-a) at hj
    change d*w (p-a)+(_+d*a) ≤ d*g (p+e)+_
    have h := mul_le_mul_of_nonneg_left (show w (p-a)+a ≤ g (p+e) by linarith) hd
    linarith
  · rw [if_neg hactive,if_neg hactive,add_zero]
    have hh := mul_le_mul_of_nonneg_left hg' hd
    dsimp [s] at *
    linarith
