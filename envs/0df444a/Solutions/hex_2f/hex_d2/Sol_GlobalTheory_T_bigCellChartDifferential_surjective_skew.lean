-- Prove2me | solution 1 for GlobalTheory.T.bigCellChartDifferential_surjective_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:34.291548+00:00
-- url     : https://prove2.me/submissions/bb667106-83a5-4c83-be29-1775c8090891

import Mathlib
import Definitions.hex_12.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSurjectiveSkew
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_7f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSurjectiveSkewStatement
import Theorems.hex_ea.hex_75.Thm_GlobalTheory_CellDens_Onto_dchart_onto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (Z : Mat k r), Zᴴ * Hpk k r + Hpk k r * Z = 0 → ∃ v : EE k r, dchart k r v = Z := by
  first | exact @GlobalTheory.CellDens.Onto.dchart_onto | exact GlobalTheory.CellDens.Onto.dchart_onto | (intros; apply GlobalTheory.CellDens.Onto.dchart_onto <;> assumption)
end _root_.GlobalTheory.T
