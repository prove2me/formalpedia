-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.isBump_zero_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:24.610135+00:00
-- url     : https://prove2.me/submissions/9cf516f6-1273-4738-97c6-9ded212fb7be

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_97.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_TwMemGLs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter
open scoped ContDiff ComplexConjugate Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.LfSt
theorem _root_.solution {g : ℝ → ℝ} {T : ℝ} (h : IsBump g T) (hT : T < 0) : IsBump g 0 := by
  refine ⟨h.1, h.2.1, fun t ht => h.2.2 t (lt_trans hT ht)⟩
end PositivityTheory.RgBcC.LfSt
