-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.half_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:04.224968+00:00
-- url     : https://prove2.me/submissions/b80a4e02-9cf0-45f9-bd63-aad12070653c

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
open Formalism.BasicNotions Formalism.MainNotions.WeightFamilies NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
theorem _root_.solution (D : D7) : (D.R.f : ℝ) / 2 = D.R.n := by
  unfold Ranks.f; push_cast; ring
end GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
