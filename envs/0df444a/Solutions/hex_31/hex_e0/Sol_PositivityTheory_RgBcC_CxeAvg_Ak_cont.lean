-- Prove2me | solution 1 for PositivityTheory.RgBcC.CxeAvg.Ak_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:35:22.005681+00:00
-- url     : https://prove2.me/submissions/805923de-4400-48da-98d3-6155901928f5

import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar
import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
import Theorems.hex_a3.hex_07.Thm_PositivityTheory_RgBcC_CxeAvg_mem_GLs
import Theorems.hex_f5.hex_a3.Thm_PositivityTheory_RgBcC_CxeAvg_clm_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxeAvg
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.CxeAvg
theorem _root_.solution (hF : MatrixFrechetDerivativeAtZeroLaws) (lam : Fin n → ℤ) : Continuous (Ak (n := n) lam) := by
  have hc : ContinuousOn (fr0 (n := n) lam) (GLs n) := (hF n lam).2.2.continuousOn
  exact (clm_continuous lam).comp
    (hc.comp_continuous continuous_subtype_val (fun k => mem_GLs k))
end PositivityTheory.RgBcC.CxeAvg
