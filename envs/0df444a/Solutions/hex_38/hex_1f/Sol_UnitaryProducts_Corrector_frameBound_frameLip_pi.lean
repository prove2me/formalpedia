-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameBound_frameLip_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:27.536119+00:00
-- url     : https://prove2.me/submissions/50496000-e954-45d9-8835-7695b25bec09

module
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Theorems.hex_57.hex_1c.Thm_UnitaryProducts_Corrector_frameBound_abs_eq_frameMult
public import Theorems.hex_b2.hex_22.Thm_UnitaryProducts_Corrector_hasDerivAt_frameMult
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution :
    frameBound π=1/π^2 ∧ 2*frameLip π=1/(2*π)-4/π^3 := by
  have hp : |π| < 2*π := by rw [abs_of_pos pi_pos]; linarith [pi_pos]
  have hv : frameMult π=1/π^2 := by
    simp only [frameMult, if_neg pi_ne_zero, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two, zero_div, mul_zero, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [← abs_of_pos pi_pos, frameBound_abs_eq_frameMult hp, abs_of_pos pi_pos, hv]
  · let f : ℝ → ℝ := fun x ↦ (1-(x/2)*(Real.cos (x/2)/Real.sin (x/2)))/x^2
    have he : frameMult =ᶠ[nhds π] f := by
      filter_upwards [eventually_ne_nhds pi_ne_zero] with x hx
      simp only [frameMult, if_neg hx, Real.cot_eq_cos_div_sin, f]
    have hh := (hasDerivAt_id π).div_const 2
    have hd := ((hasDerivAt_const π (1:ℝ)).sub
      (hh.mul (hh.cos.div hh.sin (by simp only [id_eq, Real.sin_pi_div_two]; norm_num)))).div
        ((hasDerivAt_id π).pow 2) (pow_ne_zero _ pi_ne_zero)
    have hd' : HasDerivAt f (1/(4*π)-2/π^3) π := by
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, id_eq,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      field_simp; ring
    rw [(hasDerivAt_frameMult hp).unique (he.hasDerivAt_iff.mpr hd')]
    ring
end UnitaryProducts.Corrector
