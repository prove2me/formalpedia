-- Prove2me | solution 1 for Auto.aux_smoothing_realRescaled_abs_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:23:26.855351+00:00
-- url     : https://prove2.me/submissions/466c64e1-ddfa-4fd6-8fd6-6b100f4e2c21

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (psi : ℝ → ℝ) (C t x : ℝ)
    (hC : ∀ y, |psi y| ≤ C) (ht : 0 < t) :
    ‖aux_realRescaled t psi x‖ ≤ C * t⁻¹ := by
  unfold aux_realRescaled
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
  calc
    t⁻¹ * |psi (t⁻¹ * x)| ≤ t⁻¹ * C :=
      mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr ht.le)
    _ = C * t⁻¹ := mul_comm _ _
end Auto
