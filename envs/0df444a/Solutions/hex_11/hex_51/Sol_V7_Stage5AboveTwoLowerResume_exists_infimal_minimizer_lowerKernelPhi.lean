-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_lowerKernelPhi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:00:57.771867+00:00
-- url     : https://prove2.me/submissions/d9b1304a-5289-44f1-8b77-0e0570abde72

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_7e.hex_87.Thm_V7_Stage5AboveTwoLowerResume_lowerKernelPhi_radial
import Theorems.hex_8f.hex_6f.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_of_radial_kernel
import Theorems.hex_69.hex_e7.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_contDiff_two_lowerKernelPhi
import Theorems.hex_4f.hex_19.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_zero


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution
    (kernel : SmoothingKernelData p d) {r theta chi : ℝ}
    (hr : 2 < r) (hrp : r ≤ p) (htheta : 1 < theta)
    (htr : 2 * theta < r) (hchi : 0 < chi)
    (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (ell : Point d → ℝ) (hlip : IsOneLipschitz p ell) (x : Point d) :
    ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell x v ∧ lpNorm p v < chi := by
  apply exists_infimal_minimizer_of_radial_kernel kernel hchi ell x
    (by linarith : 1 ≤ p) hlip
  · rw [hkernelPhi]
    exact (Stage5AboveTwoLower.S5AGlobalC2.contDiff_two_lowerKernelPhi
      hr htheta htr).continuous
  · rw [hkernelPhi]
    exact lowerKernelPhi_zero (by linarith : 0 < r) (by linarith : 0 < theta)
  · intro u hu
    rw [hkernelPhi]
    exact lowerKernelPhi_radial (by linarith : 1 ≤ r) hrp htheta u hu
end V7.Stage5AboveTwoLowerResume
