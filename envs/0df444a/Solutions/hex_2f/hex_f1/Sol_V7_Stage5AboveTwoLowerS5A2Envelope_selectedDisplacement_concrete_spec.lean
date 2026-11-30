-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.selectedDisplacement_concrete_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:05:03.214239+00:00
-- url     : https://prove2.me/submissions/13dec6d8-292f-4d97-b0e2-27695987843f

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Theorems.hex_82.hex_03.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_lowerKernelPhi_with_margin
import Theorems.hex_a3.hex_cd.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_selectedDisplacement_spec
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_a7.hex_a4.Thm_V7_Stage5AboveTwoLower_S5ARepair_repairTheta_lt_101_div_100
import Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hlip : IsOneLipschitz p ell) (x : Point d) :
    IsInfimalMinimizer (repairKernelBase p d) chi ell x
        (selectedDisplacement (repairKernelBase p d) chi ell x) ∧
      lpNorm p (selectedDisplacement (repairKernelBase p d) chi ell x) ≤
        chi - chi / 4 := by
  apply selectedDisplacement_spec
  exact exists_infimal_minimizer_lowerKernelPhi_with_margin
    (repairKernelBase p d) (two_lt_kernelR0 hp hd)
    (min_le_left _ _) (one_lt_repairTheta hp hd)
    ((repairTheta_lt_101_div_100 hp hd).trans (by norm_num))
    (two_mul_repairTheta_lt_kernelR0 hp hd) hchi rfl ell hlip x
end V7.Stage5AboveTwoLowerS5A2Envelope
