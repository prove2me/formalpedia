-- Prove2me | solution 1 for Mata2024.Bridges.startingReserveCashIntegralFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:20.763805+00:00
-- url     : https://prove2.me/submissions/ccac75b9-2c80-41b7-bd2d-8684ec4c829d

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a8.hex_b1.Thm_Noba2021_Bridges_monotoneSecantIntegral
import Theorems.hex_d6.hex_0b.Thm_Mata2024_Bridges_startingReserveCashSqueezeFromUnitMoment
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q a x y : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    VL M q y a - VL M q x a = ∫ u in x..y, phiUp M q a u ∧
    VR M q x a - VR M q y a = ∫ u in x..y, phiDown M q a u := by
  obtain ⟨hu,hd⟩ := Noba2021.Bridges.exitPayoffsMonotone M q a hq.le
  have hneg : Monotone (fun u => -phiDown M q a u) := fun _ _ hab => neg_le_neg (hd hab)
  have H₁ := Noba2021.Bridges.monotoneSecantIntegral (fun z => VL M q z a)
    (phiUp M q a) x y hxy hu (fun b hb c hc hbc =>
      (Mata2024.Bridges.startingReserveCashSqueezeFromUnitMoment M hM q a b c hq ha
        (hx.trans hb.1) hbc (hc.2.trans hy)).1)
  have H₂ := Noba2021.Bridges.monotoneSecantIntegral (fun z => VR M q z a)
    (fun z => -phiDown M q a z) x y hxy hneg (fun b hb c hc hbc => by
      have hh := (Mata2024.Bridges.startingReserveCashSqueezeFromUnitMoment M hM q a b c hq ha
        (hx.trans hb.1) hbc (hc.2.trans hy)).2
      constructor <;> simp only [mul_neg] <;> linarith [hh.1,hh.2])
  rw [intervalIntegral.integral_neg] at H₂
  exact ⟨H₁,by linarith⟩
