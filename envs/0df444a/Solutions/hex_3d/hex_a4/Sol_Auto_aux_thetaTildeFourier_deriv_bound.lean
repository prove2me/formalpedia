-- Prove2me | solution 1 for Auto.aux_thetaTildeFourier_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:52.603132+00:00
-- url     : https://prove2.me/submissions/75aec40d-b6fc-41cc-9a78-8a48542b6442

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_33.hex_01.Thm_Auto_aux_thetaTildeFourier_deriv_zero_outside
public import Theorems.hex_e6.hex_1f.Thm_Auto_aux_thetaTildeFourier_bounds_on_annulus

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (m : ℕ) (hm : m ≤ 3) (xi : ℝ) :
    ‖iteratedDeriv m (aux_thetaTildeFourier b) xi‖ ≤
      (2 : ℝ) ^ 14 * C_uniPair := by
  by_cases hxi : xi ∈ aux_frequencyAnnulus
  · rcases aux_thetaTildeFourier_bounds_on_annulus b xi hxi with ⟨h0, h1, h2, h3⟩
    have hC : 0 ≤ C_uniPair := by norm_num [C_uniPair]
    interval_cases m <;> nlinarith
  · rw [aux_thetaTildeFourier_deriv_zero_outside b m xi hxi, norm_zero]
    norm_num [C_uniPair]
end Auto
