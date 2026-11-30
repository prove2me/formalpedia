-- Prove2me | solution 1 for Auto.aux_uniPairProfile_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:04:53.956166+00:00
-- url     : https://prove2.me/submissions/efbfa819-2f0d-4c44-8e51-514b3b029243

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_ff.hex_21.Thm_Auto_aux_uniPairK_nonneg
public import Theorems.hex_2d.hex_6e.Thm_Auto_aux_uniPairK_integrable
public import Theorems.hex_fb.hex_08.Thm_Auto_aux_uniPairK_mass
public import Theorems.hex_5a.hex_c0.Thm_Auto_aux_uniPairDensity_compact
public import Theorems.hex_10.hex_00.Thm_Auto_aux_uniPairDensity_iteratedDeriv_integrable
public import Theorems.hex_ab.hex_b3.Thm_Auto_aux_uniPair_iteratedDeriv_convolution_transfer_three
public import Theorems.hex_16.hex_d8.Thm_Auto_aux_uniPair_convolution_abs_le_of_bound
public import Theorems.hex_fe.hex_6a.Thm_Auto_aux_standardBumpFiniteDensity_four_contDiff
public import Theorems.hex_4e.hex_d7.Thm_Auto_aux_standardBumpFiniteDensity_four_sharp_iteratedDeriv


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (m : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3)
    (x : ℝ) :
    ‖iteratedDeriv m aux_uniPairProfile x‖ ≤
      if m = 1 then 8 else if m = 2 then 128 else 4096 := by
  change ‖iteratedDeriv m
    (aux_uniPairDensity ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK) x‖ ≤ _
  rw [aux_uniPair_iteratedDeriv_convolution_transfer_three aux_uniPairDensity
    aux_uniPairDensity_compact aux_standardBumpFiniteDensity_four_contDiff m hm3]
  rw [Real.norm_eq_abs]
  apply aux_uniPair_convolution_abs_le_of_bound _ aux_uniPairK _ x
  · exact aux_uniPairDensity_iteratedDeriv_integrable m hm3
  · exact aux_uniPairK_integrable
  · exact aux_uniPairK_nonneg
  · exact aux_uniPairK_mass
  · intro t
    rcases aux_standardBumpFiniteDensity_four_sharp_iteratedDeriv t with ⟨h1, h2, h3⟩
    interval_cases m
    · simpa [aux_uniPairDensity] using h1
    · simpa [aux_uniPairDensity] using h2
    · simpa [aux_uniPairDensity] using h3
end Auto
