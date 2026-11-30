-- Prove2me | solution 1 for Auto.aux_continuous_standardBumpFiniteDensity_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:56:17.824136+00:00
-- url     : https://prove2.me/submissions/ee45f914-fec6-412c-b9af-9f99ab374b14

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_68.hex_f3.Thm_Auto_aux_standardBumpIntervalDensity_integrable
public import Theorems.hex_c1.hex_0d.Thm_Auto_aux_standardBumpFiniteDensity_nonneg
public import Theorems.hex_a4.hex_c6.Thm_Auto_aux_standardBumpFiniteDensity_le_one
public import Theorems.hex_8d.hex_88.Thm_Auto_aux_continuous_standardBumpFiniteDensity_one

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
    Continuous (aux_standardBumpFiniteDensity (n + 1)) := by
  induction n with
  | zero => simpa using aux_continuous_standardBumpFiniteDensity_one
  | succ n ih =>
      change Continuous (aux_standardBumpFiniteDensity (n + 1) ⋆[
        ContinuousLinearMap.mul ℝ ℝ, volume]
          aux_standardBumpIntervalDensity (aux_standardBumpRadius (n + 1)))
      apply BddAbove.continuous_convolution_left_of_integrable
        (ContinuousLinearMap.mul ℝ ℝ)
      · refine ⟨1, ?_⟩
        rintro _ ⟨x, rfl⟩
        change ‖aux_standardBumpFiniteDensity (n + 1) x‖ ≤ 1
        rw [Real.norm_of_nonneg (aux_standardBumpFiniteDensity_nonneg (n + 1) x)]
        exact aux_standardBumpFiniteDensity_le_one (n + 1) x
      · exact ih
      · exact aux_standardBumpIntervalDensity_integrable _
end Auto
