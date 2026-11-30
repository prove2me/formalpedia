-- Prove2me | solution 1 for Auto.aux_phiJ_theta_eq_zero_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:20:21.164957+00:00
-- url     : https://prove2.me/submissions/350e58db-50bb-4254-affe-a008ba1af6a4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_01.hex_15.Thm_Auto_aux_phiJ_profile_eq_one_of_abs_le_half

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (xi : ℝ) (hxi : |xi| ≤ 1 / 64) :
    aux_phiJ_theta phi0 phi1 xi = 0 := by
  have h0 : cnWindow C_uniPair N_uniPair phi0 := hpair.1
  have h1 : cnWindow C_uniPair N_uniPair phi1 := hpair.2.1
  have hleft : |(2 : ℝ) ^ (-5 : ℤ) * xi| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
    norm_num
    linarith
  have hright : |(2 : ℝ) ^ (5 : ℤ) * xi| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
    norm_num
    linarith
  unfold aux_phiJ_theta
  rw [aux_phiJ_profile_eq_one_of_abs_le_half phi0 h0 _ hleft,
    aux_phiJ_profile_eq_one_of_abs_le_half phi1 h1 _ hright]
  ring
end Auto
