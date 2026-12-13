-- Prove2me | solution 1 for RefractedLevy2010.Bridges.profitableShiftSmallRoot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:47.975759+00:00
-- url     : https://prove2.me/submissions/9700592b-3aa8-4009-96c9-0042308352c8

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_ea.hex_e2.Thm_RefractedLevy2010_Bridges_levyMeanFromMarginalLaplace
import Theorems.hex_18.hex_6b.Thm_RefractedLevy2010_Bridges_convexPositiveSlopeBound
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : 0 < δ) (hm : Integrable (X.X 1) P)
    (hprofit : δ < ∫ ω,X.X 1 ω ∂P)
    (qn rn : ℕ → ℝ) (hqn : ∀ n, 0 < qn n) (hZero : Tendsto qn atTop (𝓝 0))
    (hrn : ∀ n, IsRoot (fun θ => X.ψ θ-δ*θ) (qn n) (rn n)) :
    let m := ∫ ω,X.X 1 ω ∂P
    (∀ n, 0 < rn n) ∧ Tendsto rn atTop (𝓝 0) ∧
    Tendsto (fun n => qn n/rn n) atTop (𝓝 (m-δ)) ∧
    Tendsto (fun θ : ℝ => X.ψ θ/θ) (𝓝[>] 0) (𝓝 m) ∧
    ∀ θ > 0, 0 < X.ψ θ := by
  intro m
  have hψ0 : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  obtain ⟨hLim,hSlope⟩ := Bridges.convexPositiveSlopeBound X.ψ m hψ0
    (levy_laplace_exponent_convexOn_nonnegative X) (Bridges.levyMeanFromMarginalLaplace X hm)
  have hr (n : ℕ) : 0 < rn n := by
    refine lt_of_le_of_ne (hrn n).1.1 (fun H => ?_)
    have hh := (hrn n).1.2
    change X.ψ (rn n)-δ*rn n = qn n at hh
    rw [← H,hψ0,mul_zero,sub_zero] at hh
    exact (hqn n).ne hh
  have hd : 0 < m-δ := sub_pos.mpr hprofit
  have hBound (n : ℕ) : rn n ≤ qn n/(m-δ) := by
    apply (le_div_iff₀ hd).2
    have hh := (hrn n).1.2
    change X.ψ (rn n)-δ*rn n = qn n at hh
    nlinarith [hSlope _ (hr n).le]
  have hrL : Tendsto rn atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n => qn n/(m-δ)) atTop (𝓝 0) := by
      simpa only [zero_div] using hZero.div_const (m-δ)
    exact squeeze_zero (fun n => (hr n).le) hBound hUpper
  have hrW : Tendsto rn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrL,Eventually.of_forall (fun n => mem_Ioi.mpr (hr n))⟩
  refine ⟨hr,hrL,?_,hLim,fun θ hθ => (mul_pos (hδ.trans hprofit) hθ).trans_le (hSlope _ hθ.le)⟩
  refine ((hLim.comp hrW).sub_const δ).congr fun n => ?_
  have hh := (hrn n).1.2
  change X.ψ (rn n)-δ*rn n = qn n at hh
  change X.ψ (rn n)/rn n - δ = qn n/rn n
  rw [← hh,sub_div,mul_div_cancel_right₀ _ (hr n).ne']
