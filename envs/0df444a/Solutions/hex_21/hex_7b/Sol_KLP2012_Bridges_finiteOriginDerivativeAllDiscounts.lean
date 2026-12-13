-- Prove2me | solution 1 for KLP2012.Bridges.finiteOriginDerivativeAllDiscounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:45:34.546618+00:00
-- url     : https://prove2.me/submissions/afbe3f20-773b-419a-a316-04036744caca

import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_74.hex_5e.Thm_KLP2012_Bridges_zeroDiscountDerivativeReadback
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_68.hex_51.Thm_AvramDividend_Classical_bv_finite_activity_scale_deriv_right_limit
import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
  (X.σ = 0 → X.ν (Iio (0 : ℝ)) < ⊤ → Tendsto (deriv W) (𝓝[>] (0 : ℝ)) (𝓝 (((X.ν (Iio (0 : ℝ))).toReal + q)/(X.drift^2)))) := by
  intro hσ hF
  have hBV : X.BoundedVariation := by
    refine ⟨hσ,?_⟩
    calc
      (∫⁻ y in Ioo (-1:ℝ) 0,ENNReal.ofReal |y| ∂X.ν) ≤∫⁻ _ in Ioo (-1:ℝ) 0,(1:ℝ≥0∞) ∂X.ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := X.ν)] with y hy
        rw [← ENNReal.ofReal_one,abs_of_neg hy.2]
        exact ENNReal.ofReal_le_ofReal (by linarith [hy.1])
      _ = X.ν (Ioo (-1:ℝ) 0) := by simp
      _ ≤ X.ν (Iio (0:ℝ)) := measure_mono Ioo_subset_Iio_self
      _ < ⊤ := hF
  have hd : 0<X.drift := lt_of_not_ge (fun h=>hX.1 ⟨hBV,Or.inl h⟩)
  rcases eq_or_lt_of_le hq with rfl|hpos
  · have hδ : RefractedLevy2010.Standing X (X.drift/2) := ⟨by linarith,fun _=>by linarith⟩
    obtain ⟨V,_,_,_,hV,_,_,_,_⟩ := RefractedLevy2010.scalePair X (X.drift/2) hδ 1 zero_le_one
    have hX0 : ¬ (X.BoundedVariation ∧ X.drift≤0) := fun h=>hd.not_ge h.2
    have hW0 := RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding X hX0 0 le_rfl W hW
    have hV0 := RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding X hX0 1 zero_le_one V hV
    simp only [if_pos hBV] at hW0 hV0
    have H := KLP2012.Bridges.zeroDiscountDerivativeReadback X hX W V hW hV
    rw [hV0,hW0] at H
    have HH := (bv_finite_activity_scale_deriv_right_limit X hX 1 one_pos V hV hBV hF).sub H
    have EQ : (1+(X.ν (Iio (0:ℝ))).toReal)/X.drift^2-X.drift⁻¹*X.drift⁻¹=
        ((X.ν (Iio (0:ℝ))).toReal+0)/X.drift^2 := by
      field_simp
      ring
    rw [EQ] at HH
    refine HH.congr' ?_
    exact Eventually.of_forall fun y=>by ring
  · simpa only [add_comm] using
      bv_finite_activity_scale_deriv_right_limit X hX q hpos W hW hBV hF
