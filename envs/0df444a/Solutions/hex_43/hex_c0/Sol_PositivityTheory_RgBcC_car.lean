-- Prove2me | solution 1 for PositivityTheory.RgBcC.car
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:10:27.185205+00:00
-- url     : https://prove2.me/submissions/4683b802-88b0-457e-afb2-bcd6f5d8670a

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_35.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ContractLeftMap
import Theorems.hex_d6.hex_33.Thm_PositivityTheory_RgBcC_Cxb_creL_eq
import Theorems.hex_f0.hex_7f.Thm_PositivityTheory_RgBcC_Cxb_annL_eq
import Theorems.hex_c7.hex_35.Thm_PositivityTheory_RgBcC_Cxb_matL_mul
import Theorems.hex_eb.hex_cd.Thm_PositivityTheory_RgBcC_Cxb_matL_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Cxb
namespace PositivityTheory.RgBcC
theorem _root_.solution : Car := by
  intro n v w
  rw [annL_eq, creL_eq, ← matL_mul, ← matL_mul, ← map_add, ← matL_one, ← map_smul]
  congr 1
  apply LinearMap.ext
  intro y
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
    LinearMap.mul_apply', LinearMap.mul_apply', CliffordAlgebra.contractLeft_ι_mul]
  show (w ⬝ᵥ v) • y - _ + _ = _
  abel
end PositivityTheory.RgBcC
