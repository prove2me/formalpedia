-- Prove2me | solution 1 for TelehealthParity.Access.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @YannFournier
-- created : 2026-12-14T14:00:45.569553+00:00
-- url     : https://prove2.me/submissions/787b2868-65a3-4ac6-9b74-87e114d4d608

import Mathlib
import Definitions.hex_0e.hex_89.Def_TelehealthParity_Access_Setting

open TelehealthParity.Access

theorem solution (p : Params) (hp : p.Standing) (q : ℝ) (hq : 0 < q)
    (hκ : 0 < kappa p q) (hκ' : kappa p q ≤ 1 / (1 + Real.sqrt q) ^ 2)
    (hD : 0 < (1 - q) * p.V - p.cT) :
    (0 < thetaT p q ∧ thetaT p q < thetaO p q ∧ thetaO p q < 1) ↔
      (q < 1 ∧ p.h / p.μ * (1 / ((1 - q) * p.V - p.cT) + 1 / (p.V - p.cO - p.τ)) < 1) := by
  obtain ⟨hV, hcT, hcO, hτ, hh, hμ, hlam, hR, h2, h3⟩ := hp
  have ha : 0 < p.h / p.μ := div_pos hh hμ
  have hC : 0 < p.V - p.cO - p.τ := by linarith
  have hq1 : q < 1 := by
    by_contra hcon
    have hcon' : 1 ≤ q := not_lt.mp hcon
    nlinarith
  have hq1' : 0 < 1 + q := by linarith
  set a := p.h / p.μ with ha_def
  set B := (1 - q) * p.V - p.cT with hB_def
  set C := p.V - p.cO - p.τ with hC_def
  have eT : thetaT p q = a * (1 / B) := rfl
  have eO : thetaO p q = (1 + a * (q / B - 1 / C)) / (1 + q) := by
    show 1 / (1 + q) + p.h / ((1 + q) * p.μ) * (q / B - 1 / C) = _
    have : p.h / ((1 + q) * p.μ) = a / (1 + q) := by
      rw [ha_def]; field_simp
    rw [this]; field_simp
  have hB1 : 0 < 1 / B := one_div_pos.2 hD
  have hC1 : 0 < 1 / C := one_div_pos.2 hC
  have eq1 : q / B = q * (1 / B) := by ring
  rw [eT, eO]
  constructor
  · rintro ⟨_, h2', _⟩
    refine ⟨hq1, ?_⟩
    rw [lt_div_iff₀ hq1', eq1] at h2'
    nlinarith
  · rintro ⟨_, hs⟩
    refine ⟨mul_pos ha hB1, ?_, ?_⟩
    · rw [lt_div_iff₀ hq1', eq1]
      nlinarith
    · rw [div_lt_one hq1', eq1]
      nlinarith [mul_pos ha hB1, mul_pos ha hC1, mul_pos hq hB1]
