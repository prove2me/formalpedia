-- Prove2me | solution 1 for UnitaryProducts.PaperProof.tendsto_gap_div_cos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:43.502157+00:00
-- url     : https://prove2.me/submissions/4d47b28d-ed47-4633-b66b-4766a6083b1a

module
public import Mathlib
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Theorems.hex_71.hex_10.Thm_UnitaryProducts_PaperProof_cos_gap_identity

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Tendsto (fun θ : ℝ ↦ θ / Real.cos ((2 * π - θ) / 4)) (𝓝[>] 0) (𝓝 4) := by
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  have hsinc : ContinuousAt (fun θ : ℝ ↦ Real.sinc (θ / 4)) 0 :=
    (Real.continuous_sinc.comp (continuous_id.div_const 4)).continuousAt
  have hs0 : Real.sinc ((0 : ℝ) / 4) ≠ 0 := by rw [zero_div, Real.sinc_zero]; norm_num
  have hcontinuous : ContinuousAt (fun θ : ℝ ↦ 4 / Real.sinc (θ / 4)) 0 :=
    continuousAt_const.div hsinc hs0
  have hlimit : Tendsto (fun θ : ℝ ↦ 4 / Real.sinc (θ / 4)) (𝓝[>] 0) (𝓝 4) := by
    simpa only [zero_div, Real.sinc_zero, div_one] using
      hcontinuous.tendsto.mono_left nhdsWithin_le_nhds
  refine hlimit.congr' ?_
  filter_upwards [hev] with θ hθ
  have hs : Real.sin (θ / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])).ne'
  rw [cos_gap_identity, Real.sinc_of_ne_zero (div_ne_zero hθ.1.ne' four_ne_zero)]
  field_simp
end UnitaryProducts.PaperProof
