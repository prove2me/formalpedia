-- Prove2me | solution 1 for Auto.aux_fourier_standardBump_eq_one_on
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:45.266682+00:00
-- url     : https://prove2.me/submissions/e97cd94f-91aa-4aa7-b825-9884c27ec241

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_72.hex_13.Thm_Auto_aux_standardBumpFiniteDensity_eq_one_on_stated
public import Theorems.hex_b2.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_tendsto_fourier_standardBump

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (xi : ℝ)
    (hxi : xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi = 1 := by
  have hdens := aux_standardBumpFiniteDensity_tendsto_fourier_standardBump xi
  have hone (n : ℕ) : aux_standardBumpFiniteDensity (n + 1) xi = 1 := by
    apply aux_standardBumpFiniteDensity_eq_one_on_stated (n + 1) xi
    have htail : 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by positivity
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have honeTend : Tendsto (fun n : ℕ => (aux_standardBumpFiniteDensity (n + 1) xi : ℂ))
      atTop (nhds 1) := by
    convert tendsto_const_nhds using 1
    funext n
    simp [hone n]
  exact tendsto_nhds_unique hdens honeTend
end Auto
