-- Prove2me | solution 1 for Auto.aux_windowRescale_fourier_zero_of_inv_lt_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:11:13.86396+00:00
-- url     : https://prove2.me/submissions/5eff723d-e783-4e66-8f50-1a695840e24a

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_82.hex_77.Thm_Auto_aux_windowRescale_fourier_zero_of_abs_mul_gt_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (phi : SchwartzMap ℝ ℝ) (hwin : cnWindow C_uniPair N_uniPair phi)
    {t : ℝ} (ht : 0 < t) (xi : ℝ) (hxi : t⁻¹ < |xi|) :
    FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) xi = 0 := by
  apply aux_windowRescale_fourier_zero_of_abs_mul_gt_one phi hwin ht xi
  rw [abs_mul, abs_of_pos ht]
  calc
    1 = t * t⁻¹ := by field_simp [ne_of_gt ht]
    _ < t * |xi| := mul_lt_mul_of_pos_left hxi ht
end Auto
