-- Prove2me | solution 1 for PositivityTheory.RgBcC.CxeAvg.Fk_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:27:38.526165+00:00
-- url     : https://prove2.me/submissions/4ca48a6c-62ad-42b0-9394-dd7c1edff360

import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar
import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
import Theorems.hex_ba.hex_ae.Thm_PositivityTheory_RgBcC_CxeAvg_Fk_cont
import Theorems.hex_18.hex_87.Thm_PositivityTheory_RgBcC_CxeAvg_hasCompactSupport_UK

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
theorem _root_.solution (hF : MatrixFrechetDerivativeAtZeroLaws) (lam : Fin n → ℤ) : Integrable (Fk (n := n) lam) (Measure.haar : Measure (UK n)) :=
  (Fk_cont hF lam).integrable_of_hasCompactSupport (hasCompactSupport_UK _)
end PositivityTheory.RgBcC.CxeAvg
