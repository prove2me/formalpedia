-- Prove2me | solution 1 for Auto.aux_sd_translation_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:13:12.84554+00:00
-- url     : https://prove2.me/submissions/ed0687ae-92e1-4941-b551-7657c68c8e59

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
theorem _root_.solution
    (f : ℝ → ℝ) (hf : Integrable f) (p : ℝ) :
    (∫ x : ℝ, ‖f (x - p) - f x‖) ≤ 2 * ∫ x : ℝ, ‖f x‖ := by
  have hshift : Integrable (fun x : ℝ => f (x - p)) := hf.comp_sub_right p
  have hleft : Integrable (fun x : ℝ => ‖f (x - p) - f x‖) := (hshift.sub hf).norm
  have hright : Integrable (fun x : ℝ => ‖f (x - p)‖ + ‖f x‖) := hshift.norm.add hf.norm
  calc
    (∫ x : ℝ, ‖f (x - p) - f x‖) ≤
        ∫ x : ℝ, (‖f (x - p)‖ + ‖f x‖) := by
          exact integral_mono hleft hright (fun x => norm_sub_le _ _)
    _ = (∫ x : ℝ, ‖f (x - p)‖) + ∫ x : ℝ, ‖f x‖ := by
      rw [integral_add hshift.norm hf.norm]
    _ = 2 * ∫ x : ℝ, ‖f x‖ := by
      rw [integral_sub_right_eq_self (fun x : ℝ => ‖f x‖) p]
      ring
end Auto
