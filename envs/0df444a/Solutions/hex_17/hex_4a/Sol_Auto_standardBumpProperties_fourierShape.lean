-- Prove2me | solution 1 for Auto.standardBumpProperties_fourierShape
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:11:48.394298+00:00
-- url     : https://prove2.me/submissions/07a92e55-3e8d-4bd2-b354-5bd1603f7e0d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a0.hex_7d.Thm_Auto_aux_fourier_standardBump_range
public import Theorems.hex_4f.hex_9f.Thm_Auto_aux_fourier_standardBump_support
public import Theorems.hex_05.hex_12.Thm_Auto_aux_fourier_standardBump_eq_one_on

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    (∀ xi : ℝ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi = r) ∧
    Function.support (𝓕 (fun x : ℝ => (standardBump x : ℂ))) ⊆ Set.Icc (-1 : ℝ) 1 ∧
    ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi = 1 := by
  exact ⟨aux_fourier_standardBump_range,
    aux_fourier_standardBump_support,
    fun xi hxi => aux_fourier_standardBump_eq_one_on xi hxi⟩
end Auto
