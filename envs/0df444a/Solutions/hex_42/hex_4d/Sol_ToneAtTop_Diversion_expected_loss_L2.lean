-- Prove2me | solution 1 for ToneAtTop.Diversion.expected_loss_L2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:45.949315+00:00
-- url     : https://prove2.me/submissions/45b08a49-5079-43fd-b319-b02bdd6af355

import Mathlib
import Definitions.hex_1d.hex_60.Def_ToneAtTop_Diversion_Model

open ToneAtTop.Diversion

theorem solution (P : Params) (hS : P.Standing) (c : ℝ)
    (hc0 : 1 - P.tau / P.xbar ≤ c) (hc1 : c < 1) :
    expectedLoss P c =
      (1 / 2 : ℝ) * (1 - P.p) * (1 - c) * P.xbar + P.lam / (1 - c) := by
  rcases hS with ⟨hxbar_pos, hlam_pos, hp_pos, hp_lt_one, hbeta_lt_one,
    hgamma_pos, hgamma_lt_one, heta_pos, htau_lt_xbar⟩

  have htau_pos : 0 < P.tau := by
    rw [Params.tau]
    exact div_pos (mul_pos (by linarith [hbeta_lt_one]) heta_pos) hgamma_pos

  -- On the interval under consideration, the high type never diverts,
  -- while the low type always diverts for x > 0.
  have h_expected : ∀ c ∈ Set.Ico (1 - P.tau / P.xbar) 1,
      expectedLoss P c =
        (1 - P.p) * (1 - c) * P.xbar / 2 + P.lam / (1 - c) := by
    intro c hc
    have hc_lt_one : c < 1 := hc.2
    have hc_lower : 1 - P.tau / P.xbar ≤ c := hc.1
    have h1mc_pos : 0 < 1 - c := by linarith
    have h1mc_nonneg : 0 ≤ 1 - c := h1mc_pos.le
    have h1mc_le_tau_div : 1 - c ≤ P.tau / P.xbar := by linarith

    -- The high type's diversion indicator is always false on `Icc 0 xbar`.
    have h_high_not :
        ∀ x ∈ Set.Icc (0 : ℝ) P.xbar, ¬ Noncompliant P c x P.ηH := by
      intro x hxIcc hnc
      rw [Noncompliant, utilCompliant, utilNoncompliant] at hnc
      have hbase : (1 - P.β) * P.ηH < P.γ * (1 - c) * x := by
        nlinarith [hnc]
      have hcx_le_tau : (1 - c) * x ≤ P.tau := by
        calc
          (1 - c) * x ≤ (1 - c) * P.xbar :=
            mul_le_mul_of_nonneg_left hxIcc.2 h1mc_nonneg
          _ ≤ (P.tau / P.xbar) * P.xbar :=
            mul_le_mul_of_nonneg_right h1mc_le_tau_div hxbar_pos.le
          _ = P.tau := by field_simp [hxbar_pos.ne']
      have hgamma_tau : P.γ * P.tau = (1 - P.β) * P.ηH := by
        rw [Params.tau]
        field_simp [hgamma_pos.ne']
      have hle : P.γ * (1 - c) * x ≤ (1 - P.β) * P.ηH := by
        calc
          P.γ * (1 - c) * x = P.γ * ((1 - c) * x) := by ring
          _ ≤ P.γ * P.tau := mul_le_mul_of_nonneg_left hcx_le_tau hgamma_pos.le
          _ = (1 - P.β) * P.ηH := hgamma_tau
      linarith

    -- The low type's diversion indicator is true for all x > 0.
    have h_low_noncomp : ∀ x : ℝ, 0 < x → Noncompliant P c x 0 := by
      intro x hxpos
      rw [Noncompliant, utilCompliant, utilNoncompliant]
      simp
      exact mul_pos (mul_pos hgamma_pos h1mc_pos) hxpos

    have hdiv_high :
        ∀ x ∈ Set.Icc (0 : ℝ) P.xbar, diverted P c x P.ηH = 0 := by
      intro x hxIcc
      rw [diverted]
      simp [h_high_not x hxIcc]

    have hdiv_low :
        ∀ x ∈ Set.Icc (0 : ℝ) P.xbar, diverted P c x 0 = (1 - c) * x := by
      intro x hxIcc
      by_cases hx0 : x = 0
      · subst x
        simp [diverted, Noncompliant, utilCompliant, utilNoncompliant]
      · have hxpos : 0 < x := lt_of_le_of_ne hxIcc.1 (Ne.symm hx0)
        rw [diverted]
        simp [h_low_noncomp x hxpos]

    have h_integral_eq :
        (∫ x in (0 : ℝ)..P.xbar,
            (P.p * diverted P c x P.ηH + (1 - P.p) * diverted P c x 0) /
              P.xbar) =
          ∫ x in (0 : ℝ)..P.xbar,
            ((1 - P.p) * (1 - c) * x / P.xbar) := by
      apply intervalIntegral.integral_congr
      intro x hxI
      have hxIcc : x ∈ Set.Icc (0 : ℝ) P.xbar := by
        simpa [Set.uIcc_of_le hxbar_pos.le] using hxI
      dsimp only
      rw [hdiv_high x hxIcc, hdiv_low x hxIcc]
      ring

    have h_integral_eval :
        (∫ x in (0 : ℝ)..P.xbar, ((1 - P.p) * (1 - c) * x / P.xbar)) =
          (1 - P.p) * (1 - c) * P.xbar / 2 := by
      calc
        (∫ x in (0 : ℝ)..P.xbar, ((1 - P.p) * (1 - c) * x / P.xbar))
            = ∫ x in (0 : ℝ)..P.xbar,
                (((1 - P.p) * (1 - c) / P.xbar) * x) := by
              apply intervalIntegral.integral_congr
              intro x hxI
              ring
        _ = (((1 - P.p) * (1 - c) / P.xbar) *
              ∫ x in (0 : ℝ)..P.xbar, x) := by
              rw [intervalIntegral.integral_const_mul]
        _ = (1 - P.p) * (1 - c) * P.xbar / 2 := by
              rw [integral_id]
              field_simp [hxbar_pos.ne'] <;> ring

    unfold expectedLoss costK
    rw [h_integral_eq, h_integral_eval]

  rw [h_expected c ⟨hc0, hc1⟩]
  ring
