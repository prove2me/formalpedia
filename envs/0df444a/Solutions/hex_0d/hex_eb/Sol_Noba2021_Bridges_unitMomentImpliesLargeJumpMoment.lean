-- Prove2me | solution 1 for Noba2021.Bridges.unitMomentImpliesLargeJumpMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:01:35.043316+00:00
-- url     : https://prove2.me/submissions/917f5790-5508-41de-9037-9510a6a0d93d

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_b0.hex_6b.Thm_Noba2021_Bridges_cosineTonelliImpliesLargeMoment
import Theorems.hex_7a.hex_0c.Thm_Noba2021_Bridges_cosineTonelliFiniteMeasureMoment
import Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
import Theorems.hex_3c.hex_59.Thm_Noba2021_Bridges_realPartLevyExponent
import Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hX : Integrable (M.X 1) P) :
    (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂M.ν) < ⊤ := by
  let μ := P.map (M.X 1)
  have hm : Measurable (M.X 1) := (M.adapted 1).mono (F.le 1) le_rfl
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  letI : SigmaFinite M.ν := Noba2021.Bridges.levyMeasureSigmaFinite M.ν
    ⟨M.triplet.1,M.triplet.2.1⟩
  have hμ : Integrable (fun z : ℝ => |z|) μ :=
    (integrable_map_measure measurable_abs.aestronglyMeasurable hm.aemeasurable).mpr hX.abs
  have hfin := (Noba2021.Bridges.cosineTonelliFiniteMeasureMoment μ).mp hμ
  obtain ⟨Ψ,hψ,hre,hb,_⟩ := Noba2021.Bridges.realPartLevyExponent M
  let C := (M.σ2 : ℝ)/2 + 2 * ∫ z, min (1:ℝ) (z^2) ∂M.ν
  have hle (t : ℝ) (ht : t ∈ Ioc 0 1) :
      (∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂M.ν) ≤
        ENNReal.ofReal (Real.exp C) *
          ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ := by
    have hab : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have hb' := hb t hab
    have hC : -C ≤ (Ψ t).re := by simpa [C] using neg_le_neg hb'.2
    have h0 : (Ψ t).re ≤ 0 := neg_nonneg.mp hb'.1
    have hreal := (Noba2021.Bridges.characteristicRealExponentBounds (Ψ t) C h0 hC).2.1
    have hcosint : Integrable (fun z : ℝ => (1-Real.cos (t*z))/t^2) M.ν :=
      (hre t).1.div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hcosint
      (Eventually.of_forall (fun z => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))),
      integral_div, Noba2021.Bridges.cosineCharacteristicKernel μ t,
      ← ENNReal.ofReal_mul (Real.exp_pos C).le]
    apply ENNReal.ofReal_le_ofReal
    have hψ' : charFun μ t = Complex.exp (Ψ t) := hψ t
    rw [hψ',← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hgauss : 0 ≤ (M.σ2 : ℝ)*t^2/2 := by positivity
    linarith [(hre t).2]
  apply Noba2021.Bridges.cosineTonelliImpliesLargeMoment M.ν
  apply lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc hle)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
