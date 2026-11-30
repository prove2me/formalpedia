-- Prove2me | solution 1 for Kyprianou.Ch05.cosineExponentialMixedSmallMeanUniformV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:21:28.745822+00:00
-- url     : https://prove2.me/submissions/321badf0-1b23-4313-b8ec-7410b143ed0e

import Mathlib
import Theorems.hex_2b.hex_e1.Thm_Kyprianou_Ch05_cosineExponentialSmallMeanV1
import Theorems.hex_e3.hex_5a.Thm_Kyprianou_Ch05_eventualIntegratedMeanBoundV1
open MeasureTheory Filter Set Function
open scoped ENNReal
set_option autoImplicit false
theorem solution
    (t : ℝ) (ht : 0 < t) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      μ {0} = 0 → ∀ m : ℝ, M ≤ m →
      ∃ R : ℝ, ∀ U : ℝ, R ≤ U →
        (∫⁻ u in Icc (0 : ℝ) U,
          ∫⁻ z, ENNReal.ofReal (Real.exp (-2 * t * (m * (1 - Real.cos (u * z)))))
            ∂μ ∂volume) * (ENNReal.ofReal U)⁻¹ ≤ ε := by
  by_cases htop : ε = ⊤
  · subst ε
    exact ⟨1, zero_lt_one, fun μ _ hzero m hm => ⟨1, fun U hU => le_top⟩⟩
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hlt : ε / 2 < ε := ENNReal.half_lt_self hε.ne' htop
  obtain ⟨M, hM, hmmean⟩ :=
    Kyprianou.Ch05.cosineExponentialSmallMeanV1 t ht (ε / 2) hhalf
  refine ⟨M, hM, ?_⟩
  intro μ hprob hzero m hm
  have hm0 : 0 ≤ m := hM.le.trans hm
  let H (u z : ℝ) := ENNReal.ofReal (Real.exp (-2 * t * (m * (1 - Real.cos (u * z)))))
  have hH : Measurable (uncurry H) := by
    dsimp [H, uncurry]
    fun_prop
  have hH1 (u z : ℝ) : H u z ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith : -2 * t ≤ 0)
      (mul_nonneg hm0 (sub_nonneg.mpr (Real.cos_le_one _))))).trans_eq Real.exp_zero
  let F (U z : ℝ) := (∫⁻ u in Icc 0 U, H u z ∂volume) * (ENNReal.ofReal U)⁻¹
  have hF (U : ℝ) : Measurable (F U) :=
    (hH.lintegral_prod_left').mul measurable_const
  have hF1 (U z : ℝ) : F U z ≤ 1 := by
    have h : (∫⁻ u in Icc 0 U, H u z ∂volume) ≤ ENNReal.ofReal U := by
      calc
        _ ≤ ∫⁻ _ in Icc (0 : ℝ) U, (1 : ℝ≥0∞) ∂volume :=
          lintegral_mono fun u => hH1 u z
        _ = _ := by simp [Real.volume_Icc]
    by_cases hU : 0 < U
    · exact (mul_le_mul_left h _).trans_eq
        (ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hU)) ENNReal.ofReal_ne_top)
    · have hz : ENNReal.ofReal U = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hU)
      have hzero' := le_antisymm (h.trans_eq hz) bot_le
      simp [F, hzero']
  have hne : ∀ᵐ z ∂μ, z ≠ 0 := by
    rw [ae_iff]
    simpa using hzero
  have hsmall : ∀ᵐ z ∂μ, ∃ R : ℝ, ∀ U : ℝ, R ≤ U → F U z ≤ ε / 2 := by
    filter_upwards [hne] with z hz
    exact hmmean m z hm hz
  obtain ⟨R, hR⟩ := Kyprianou.Ch05.eventualIntegratedMeanBoundV1 μ F hF hF1
    (ε / 2) ε hlt hsmall
  refine ⟨R, fun U hU => ?_⟩
  have h := hR U hU
  dsimp [F] at h
  have hmeas : Measurable (fun z => ∫⁻ u in Icc 0 U, H u z ∂volume) :=
    hH.lintegral_prod_left'
  rw [lintegral_mul_const _ hmeas] at h
  have hswap : (∫⁻ u in Icc 0 U, ∫⁻ z, H u z ∂μ ∂volume) =
      ∫⁻ z, ∫⁻ u in Icc 0 U, H u z ∂volume ∂μ :=
    lintegral_lintegral_swap hH.aemeasurable
  change (∫⁻ u in Icc 0 U, ∫⁻ z, H u z ∂μ ∂volume) * _ ≤ _
  rw [hswap]
  exact h

