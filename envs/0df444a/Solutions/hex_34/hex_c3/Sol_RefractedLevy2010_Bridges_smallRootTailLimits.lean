-- Prove2me | solution 1 for RefractedLevy2010.Bridges.smallRootTailLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:02:03.135469+00:00
-- url     : https://prove2.me/submissions/e7d9bf46-0bc4-4160-a0b7-7212384f73fe

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_26.hex_e2.Thm_RefractedLevy2010_Bridges_rootTailAlgebra
import Theorems.hex_22.hex_b1.Thm_RefractedLevy2010_Bridges_compactProductIntegralLimit
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (δ : ℝ) (hδ : 0 < δ) (qn rn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n)
    (hr : ∀ n, 0 < rn n) (hr0 : Tendsto rn atTop (𝓝 0))
    (hEq : ∀ n, X.ψ (rn n)-qn n = δ*rn n)
    (W : ℝ → ℝ) (Wn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hWpt : ∀ y, Tendsto (fun n => Wn n y) atTop (𝓝 (W y))) :
    ∀ b ≥ 0,
      Tendsto (fun n => rn n*tailLaplace (Wn n) (rn n) b) atTop (𝓝 δ⁻¹) ∧
      Tendsto (fun n => tailLaplace (deriv (Wn n)) (rn n) b) atTop (𝓝 (δ⁻¹-W b)) := by
  intro b hb
  let L (n : ℕ) := ∫ y in (0 : ℝ)..b,Real.exp (-rn n*y)*Wn n y
  have hShape (n : ℕ) := Bridges.classicalScaleGlobalShape (Wn n) (hWn n).1
    (hWn n).2.1 (hWn n).2.2.1 (hWn n).2.2.2.1
  let M := |W b|+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hWbound : ∀ᶠ n in atTop, ∀ y ∈ Icc (0 : ℝ) b, ‖Wn n y‖ ≤ M := by
    filter_upwards [(tendsto_order.mp (hWpt b)).2 M (by dsimp [M]; linarith [le_abs_self (W b)])]
      with n hn y hy
    rw [Real.norm_eq_abs,abs_of_nonneg ((hShape n).2.2 _)]
    exact ((hShape n).2.1 hy.2).trans hn.le
  have hE (y : ℝ) : Tendsto (fun n => Real.exp (-rn n*y)) atTop (𝓝 1) := by
    simpa only [neg_zero,zero_mul,Real.exp_zero] using (hr0.neg.mul_const y).rexp
  have hEB : ∀ᶠ n in atTop, ∀ y ∈ Icc (0 : ℝ) b, ‖Real.exp (-rn n*y)‖ ≤ 1 :=
    Eventually.of_forall fun n y hy => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr n).le) hy.1)
  have ht := Bridges.compactProductIntegralLimit (fun n y => Real.exp (-rn n*y)) Wn
    (fun _ => 1) W 0 b 1 M hb zero_le_one hM (fun n => by fun_prop) (fun n => (hShape n).1)
    (fun y _ => hE y) (fun y _ => hWpt y) hEB hWbound
  have hL : Tendsto L atTop (𝓝 (∫ y in (0 : ℝ)..b,W y)) := by simpa only [L,one_mul] using ht
  have hRZ : Tendsto (fun n => δ⁻¹-rn n*L n) atTop (𝓝 δ⁻¹) := by
    simpa only [zero_mul,sub_zero] using tendsto_const_nhds.sub (hr0.mul hL)
  have hA (n : ℕ) := Bridges.rootTailAlgebra X hX δ (qn n) (rn n) b hδ (hqn n) (hr n) hb (hEq n) (Wn n) (hWn n)
  refine ⟨hRZ.congr (fun n => (hA n).1.symm),?_⟩
  have hG := hRZ.sub ((hE b).mul (hWpt b))
  simpa only [one_mul] using hG.congr (fun n => (hA n).2.symm)
