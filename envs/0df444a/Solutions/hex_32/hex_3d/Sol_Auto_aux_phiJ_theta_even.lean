-- Prove2me | solution 1 for Auto.aux_phiJ_theta_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:07.098579+00:00
-- url     : https://prove2.me/submissions/68b32a0f-7766-4dd6-b99b-649acf9140c3

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_1d.hex_a2.Thm_Auto_aux_phiJ_profile_even_of_window

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (xi : ℝ) :
    aux_phiJ_theta phi0 phi1 (-xi) = aux_phiJ_theta phi0 phi1 xi := by
  unfold aux_phiJ_theta
  rw [show (2 : ℝ) ^ (-5 : ℤ) * -xi = -((2 : ℝ) ^ (-5 : ℤ) * xi) by ring,
    show (2 : ℝ) ^ (5 : ℤ) * -xi = -((2 : ℝ) ^ (5 : ℤ) * xi) by ring,
    aux_phiJ_profile_even_of_window phi0 hpair.1,
    aux_phiJ_profile_even_of_window phi1 hpair.2.1]
end Auto
