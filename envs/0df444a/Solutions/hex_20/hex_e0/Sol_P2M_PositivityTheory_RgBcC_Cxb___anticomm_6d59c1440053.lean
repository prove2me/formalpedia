-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC_Cxb___anticomm_6d59c1440053
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:33.683551+00:00
-- url     : https://prove2.me/submissions/e4b174d4-7f34-47d3-93f8-b5b58a13363c

import Definitions.hex_35.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ContractLeftMap
import Definitions.hex_b8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ToLinSmulOne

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
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxb
open PositivityTheory.RgBcC
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxb
theorem _root_.solution (a b : Md n → ℂ) : ιE n a * ιE n b = -(ιE n b * ιE n a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)
end PositivityTheory.RgBcC.Cxb
