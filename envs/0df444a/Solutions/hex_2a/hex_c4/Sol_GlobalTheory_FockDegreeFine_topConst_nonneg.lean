-- Prove2me | solution 1 for GlobalTheory.FockDegreeFine.topConst_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:04:29.200665+00:00
-- url     : https://prove2.me/submissions/b33068df-eff6-4cec-916f-17f68ce8a32e

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLossDegreeBounds
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_a6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuAbsPlaceFine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G NumberField GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds
open GlobalTheory GlobalTheory.FockDegreeFine
open Classical GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.FockDegreeFine
theorem _root_.solution {c : ℝ} (hc : 0 ≤ c) (τ : D.what₂.Tau) : 0 ≤ topConst D c τ := by
  unfold topConst
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · exact hc
  · exact le_rfl
end GlobalTheory.FockDegreeFine
