-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.conjT_tT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:53:39.294053+00:00
-- url     : https://prove2.me/submissions/96fc9d0d-5f93-4a6e-b001-d6ade6764a4d

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (k r : ℕ) : (tT k r)ᴴ = tTi k r := by
  rw [tT, tTi, Matrix.diagonal_conjTranspose]
  rfl
end Formalism.MainNotions.S.Pv.Frames
