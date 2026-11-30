-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairSelectedGradient_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:06:46.427558+00:00
-- url     : https://prove2.me/submissions/baf64383-ee10-44df-8d5e-d61e18b0202a

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Theorems.hex_2f.hex_f1.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_selectedDisplacement_concrete_spec
import Theorems.hex_18.hex_f3.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_localSmoothingValue_supporting_of_minimizers
import Theorems.hex_c2.hex_58.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lowerKernelPhi_convex
import Theorems.hex_c0.hex_2b.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_lowerKernelPhi_coordinateGradient
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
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
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hlip : IsOneLipschitz p ell) (x y : Point d) :
    localSmoothingValue (repairKernelBase p d) chi ell x +
        O3.pairing
          (selectedEnvelopeGradient (repairKernelBase p d) chi ell x) (y - x) ≤
      localSmoothingValue (repairKernelBase p d) chi ell y := by
  exact localSmoothingValue_supporting_of_minimizers
    (repairKernelBase p d) hchi ell hconv
    (lowerKernelPhi_convex (by linarith [two_lt_kernelR0 hp hd] : 1 ≤ kernelR0 p d)
      (one_lt_repairTheta hp hd))
    (lowerKernelPhi_coordinateGradient (two_lt_kernelR0 hp hd)
      (one_lt_repairTheta hp hd)
      (two_mul_repairTheta_lt_kernelR0 hp hd))
    (selectedDisplacement_concrete_spec hp hd hchi ell hlip x).1
    (selectedDisplacement_concrete_spec hp hd hchi ell hlip y).1
end V7.Stage5AboveTwoLowerS5A2Envelope
