-- Prove2me | solution 1 for PositivityTheory.RgUd.Cell.openCell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:05:24.902902+00:00
-- url     : https://prove2.me/submissions/beead7b8-9052-4785-82e8-ae75b6f2c82f

import Definitions.hex_b6.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_OpenCell
import Definitions.hex_4b.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_PiTensorNontriviality_ExpLow
import Definitions.hex_df.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCell
import Theorems.hex_e1.hex_dd.Thm_PositivityTheory_RgUd_CellA_openCell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Cell
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Cell
theorem _root_.solution : PositivityTheory.RgUd.OpenCell k := PositivityTheory.RgUd.CellA.openCell k
end PositivityTheory.RgUd.Cell
