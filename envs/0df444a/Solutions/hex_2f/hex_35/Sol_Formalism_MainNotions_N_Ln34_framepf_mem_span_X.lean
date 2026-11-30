-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_mem_span_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:36.284915+00:00
-- url     : https://prove2.me/submissions/5e767be0-43ff-4e8f-8d5b-bb9752abe4b7

import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_fe.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open PowerSeries DualFramesAlt.FrameAbs
variable {O : Type} [CommRing O] [IsDomain O] {d : ℕ}
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (a : PowerSeries O) :
    a ∈ Ideal.span {(X : PowerSeries O)} ↔ constantCoeff a = 0 := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
end Formalism.MainNotions.N.Ln34
