-- Prove2me | solution 1 for V7.smoothingKernelConstruction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:43.816829+00:00
-- url     : https://prove2.me/submissions/6a6efceb-7544-4d3c-b480-924bcf9974a6

import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Theorems.hex_e5.hex_86.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairMpd_universal_bound
import Theorems.hex_85.hex_fe.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_assumptions
import Theorems.hex_ee.hex_9f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_raw_hessian_bound
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0


set_option autoImplicit true
open V7
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
namespace V7
theorem _root_.solution : SmoothingKernelConstructionStatement := by
  let C : ℝ := 15 * Real.exp (2 / 3)
  refine ⟨C, by positivity, ?_⟩
  intro p hp d hd
  refine ⟨kernelR0 p d, repairTheta p d, repairKernel p d,
    rfl, one_lt_repairTheta hp hd,
    two_mul_repairTheta_lt_kernelR0 hp hd, rfl,
    repairKernel_assumptions hp hd,
    repairKernel_raw_hessian_bound hp hd, ?_, ?_⟩
  · rfl
  · exact repairMpd_universal_bound hp hd
end V7
