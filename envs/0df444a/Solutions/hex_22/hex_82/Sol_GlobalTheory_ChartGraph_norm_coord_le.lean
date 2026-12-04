-- Prove2me | solution 1 for GlobalTheory.ChartGraph.norm_coord_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:08:33.990709+00:00
-- url     : https://prove2.me/submissions/72ae6121-235f-4f47-8c50-5211acc3bb5d

import Mathlib
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBottomLeftBlock
import Definitions.hex_b7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFirstColumnsEqGraphTimesTopBlock
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGraphCoordinatesOpNormLeOfSmall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ChartGraph
open GlobalTheory GlobalTheory.ChartGraph
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ChartGraph
theorem _root_.solution (X : Data E r) (z : V (nd X)) (k : Fin (nd X)) : ‖z k‖ ≤ ‖z‖ :=
  PiLp.norm_apply_le z k
end GlobalTheory.ChartGraph
