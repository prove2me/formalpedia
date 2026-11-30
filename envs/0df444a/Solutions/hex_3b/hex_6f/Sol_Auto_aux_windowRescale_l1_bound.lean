-- Prove2me | solution 1 for Auto.aux_windowRescale_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:11:33.779002+00:00
-- url     : https://prove2.me/submissions/c92298f1-cec3-46cb-9198-4fcfa59fecc4

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_c4.hex_6b.Thm_Auto_aux_window_l1_bound
public import Theorems.hex_e1.hex_29.Thm_Auto_aux_windowRescale_integral_norm_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, ‖aux_windowRescale phi t x‖) ≤ 16 * C_uniPair := by
  rw [aux_windowRescale_integral_norm_eq phi ht]
  exact aux_window_l1_bound phi hwin
end Auto
