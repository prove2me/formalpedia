-- Prove2me | solution 1 for LoanInsurance.Liquid.eq_38_price_increasing
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:39.451936+00:00
-- url     : https://prove2.me/submissions/60df0b23-caf3-4f1d-b495-2017d63e58d0

import Mathlib
import Definitions.hex_48.hex_cb.Def_LoanInsurance_Liquid_Model

open LoanInsurance.Liquid

private theorem price_lt_of_mix {ν A ψ μ x y x' y' : ℝ}
    (hA : 0 < A) (hμψ : μ < ψ) (hψ : ψ < 1) (hν : 0 < ν) (hν1 : ν < 1)
    (hx : 0 < x) (hy : 0 ≤ y) (hx' : 0 < x') (hy' : 0 ≤ y')
    (hmix : x * y' < x' * y) :
    ν * A * (ψ * x + μ * y) / (ν * (x + y) + (1 - ν) * ((1 - ψ) * x + (1 - μ) * y)) <
    ν * A * (ψ * x' + μ * y') / (ν * (x' + y') + (1 - ν) * ((1 - ψ) * x' + (1 - μ) * y')) := by
  have den (u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) :
      0 < ν * (u + v) + (1 - ν) * ((1 - ψ) * u + (1 - μ) * v) :=
    add_pos (mul_pos hν (add_pos_of_pos_of_nonneg hu hv))
      (mul_pos (sub_pos.mpr hν1) (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hψ) hu)
        (mul_nonneg (sub_nonneg.mpr (hμψ.trans hψ).le) hv)))
  rw [mul_div_assoc, mul_div_assoc, mul_lt_mul_iff_right₀ (mul_pos hν hA),
    div_lt_div_iff₀ (den x y hx hy) (den x' y' hx' hy')]
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr hμψ) (sub_pos.mpr hmix) using 1
  ring

theorem solution (P : Params) (hP : P.Standing) (m m' η p η' p' : ℝ)
    (hm : 0 ≤ m) (hmm' : m < m') (hm' : m' ≤ 1)
    (hη0 : 0 < η) (hη1 : η < P.etaBar) (hη'0 : 0 < η') (hη'1 : η' < P.etaBar)
    (h5 : η = (1 - P.ν) * (P.ψ - P.μ) * (P.A - p)) (h33 : p = P.price33 η m)
    (h5' : η' = (1 - P.ν) * (P.ψ - P.μ) * (P.A - p')) (h33' : p' = P.price33 η' m') :
    p < p' ∧ η' < η := by
  rcases hP with ⟨hA, _, hμψ, hψ, hν, hν1, _, hbar, h0, h1, hF, _⟩
  have hc := mul_pos (sub_pos.mpr hν1) (sub_pos.mpr hμψ)
  have hp : p < p' := by
    by_contra! hle
    have hη : η ≤ η' := by
      rw [h5, h5']
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) hc.le
    have hi : η ∈ Set.Icc 0 P.etaBar := ⟨hη0.le, hη1.le⟩
    have hi' : η' ∈ Set.Icc 0 P.etaBar := ⟨hη'0.le, hη'1.le⟩
    have hx : 0 < P.F η := h0 ▸ hF ⟨le_rfl, hbar.le⟩ hi hη0
    have hxx' := hF.monotoneOn hi hi' hη
    have hx' : P.F η' < 1 := h1 ▸ hF hi' ⟨hbar.le, le_rfl⟩ hη'1
    have hy' := mul_nonneg (sub_nonneg.mpr hx'.le) (sub_nonneg.mpr hm')
    have hy : (1 - P.F η') * (1 - m') < (1 - P.F η) * (1 - m) := by
      calc
        _ ≤ (1 - P.F η) * (1 - m') :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left hxx' _) (sub_nonneg.mpr hm')
        _ < _ := mul_lt_mul_of_pos_left (sub_lt_sub_left hmm' _) (sub_pos.mpr (hxx'.trans_lt hx'))
    have hmix := (mul_lt_mul_of_pos_left hy hx).trans_le
      (mul_le_mul_of_nonneg_right hxx' (hy'.trans hy.le))
    apply hle.not_gt
    rw [h33, h33']
    simp only [Params.price33, mul_assoc P.μ, mul_assoc (1 - P.μ)]
    exact price_lt_of_mix hA hμψ hψ hν hν1 hx (hy'.trans hy.le) (hx.trans_le hxx') hy' hmix
  refine ⟨hp, ?_⟩
  rw [h5', h5]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hp _) hc
