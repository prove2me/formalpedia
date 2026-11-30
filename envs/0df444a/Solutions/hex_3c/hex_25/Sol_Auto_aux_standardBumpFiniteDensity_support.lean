-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:31:49.276163+00:00
-- url     : https://prove2.me/submissions/d290d0e4-1e00-458e-aa28-bf751fc24046

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_61.hex_c3.Thm_Auto_aux_standardBumpRadius_nonneg
public import Theorems.hex_fb.hex_c4.Thm_Auto_aux_standardBumpRadiusSum_nonneg
public import Theorems.hex_a5.hex_39.Thm_Auto_aux_standardBumpRadiusSum_succ
public import Theorems.hex_be.hex_66.Thm_Auto_aux_standardBumpBaseDensity_support
public import Theorems.hex_cd.hex_a7.Thm_Auto_aux_standardBumpIntervalDensity_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    Function.support (aux_standardBumpFiniteDensity n) ⊆
      Set.Icc (-(3 / 4 : ℝ) - aux_standardBumpRadiusSum n)
        (3 / 4 + aux_standardBumpRadiusSum n) := by
  induction n with
  | zero =>
      simpa [aux_standardBumpFiniteDensity, aux_standardBumpRadiusSum] using
        aux_standardBumpBaseDensity_support
  | succ n ih =>
      rw [aux_standardBumpFiniteDensity]
      calc
        Function.support
            (aux_standardBumpFiniteDensity n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
              aux_standardBumpIntervalDensity (aux_standardBumpRadius n)) ⊆
            Function.support (aux_standardBumpFiniteDensity n) +
              Function.support (aux_standardBumpIntervalDensity (aux_standardBumpRadius n)) :=
          MeasureTheory.support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)
        _ ⊆ Set.Icc (-(3 / 4 : ℝ) - aux_standardBumpRadiusSum n)
            (3 / 4 + aux_standardBumpRadiusSum n) +
            Set.Icc (-(aux_standardBumpRadius n)) (aux_standardBumpRadius n) :=
          Set.add_subset_add ih (aux_standardBumpIntervalDensity_support _)
        _ = Set.Icc (-(3 / 4 : ℝ) - aux_standardBumpRadiusSum (n + 1))
            (3 / 4 + aux_standardBumpRadiusSum (n + 1)) := by
          rw [Set.Icc_add_Icc (by linarith [aux_standardBumpRadiusSum_nonneg n])
            (by linarith [aux_standardBumpRadius_nonneg n])]
          rw [aux_standardBumpRadiusSum_succ]
          congr 1 <;> ring
end Auto
