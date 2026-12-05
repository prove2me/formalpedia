-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.grid_occupation_cdf_zero_discount_cutover
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:59:13.021333+00:00
-- url     : https://prove2.me/submissions/58e2d861-20d7-4982-b9f4-e9b2b3d37e9b

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_74.hex_4e.Thm_Kyprianou_Ch08_StageB_laplace_occupation_limit_at_zero

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ≥0) (g : ℝ≥0 → ℝ≥0∞) (hg : AEMeasurable g μ)
    (W J : ℝ → ℝ → ℝ) (x a y d : ℝ) (hx : x ≤ a) (ha : 0 ≤ a)
    (hy : 0 ≤ y) (hd : 0 < d) (hStep : W 0 a < W 0 (a+d))
    (hw : ∀ z : ℝ, 0 ≤ z → Tendsto (fun q => W q z) (𝓝[>] 0) (𝓝 (W 0 z)))
    (hj : ∀ z : ℝ, 0 ≤ z → Tendsto (fun q => J q z) (𝓝[>] 0) (𝓝 (J 0 z)))
    (hPositive : ∀ q : ℝ, 0 < q → W q a < W q (a+d) →
      (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * g t ∂μ) =
        ENNReal.ofReal (W q (a-x) * ((J q (y+d) - J q y) / (W q (a+d) - W q a)) -
          J q (max (y-x) 0))) :
    (∫⁻ t, g t ∂μ) =
      ENNReal.ofReal (W 0 (a-x) * ((J 0 (y+d) - J 0 y) / (W 0 (a+d) - W 0 a)) -
        J 0 (max (y-x) 0)) := by
  let δ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hanti : Antitone δ := by
    intro m n h
    dsimp only [δ]
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr h : (m:ℝ) ≤ n) 1
  have hZero : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hRight : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hZero
      (Eventually.of_forall hpos)
  let R (q : ℝ) := W q (a-x) * ((J q (y+d)-J q y) / (W q (a+d)-W q a)) -
    J q (max (y-x) 0)
  have hDen := ((hw (a+d) (add_nonneg ha hd.le)).sub (hw a ha)).comp hRight
  have hNum := ((hj (y+d) (add_nonneg hy hd.le)).sub (hj y hy)).comp hRight
  have hR : Tendsto (fun n => R (δ n)) atTop (𝓝 (R 0)) :=
    (((hw (a-x) (sub_nonneg.mpr hx)).comp hRight).mul
      (hNum.div hDen (sub_pos.mpr hStep).ne')).sub
        ((hj (max (y-x) 0) (le_max_right _ _)).comp hRight)
  have hRE : Tendsto (fun n => ENNReal.ofReal (R (δ n))) atTop (𝓝 (ENNReal.ofReal (R 0))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR
  have hF := Kyprianou.Ch08.StageB.laplace_occupation_limit_at_zero μ g hg δ hanti hZero
  have hEv : ∀ᶠ n in atTop, 0 < W (δ n) (a+d)-W (δ n) a :=
    (tendsto_order.mp hDen).1 0 (sub_pos.mpr hStep)
  have hEq : (fun n => ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-δ n*(t:ℝ))) * g t ∂μ)
      =ᶠ[atTop] fun n => ENNReal.ofReal (R (δ n)) := by
    filter_upwards [hEv] with n hn
    exact hPositive (δ n) (hpos n) (sub_pos.mp hn)
  exact tendsto_nhds_unique (hF.congr' hEq) hRE
