-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.vecAt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:46:39.018726+00:00
-- url     : https://prove2.me/submissions/001faa21-10ce-4650-8e40-b36a69a2d75a

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {i0 i : n} (h : i ≠ i0) (z : E) : vecAt i0 z i = 1 :=
  Function.update_of_ne h ..
end Formalism.MainNotions.Gaps.LevGap
