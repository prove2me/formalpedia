-- Prove2me | Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:27:25.918846+00:00
-- url     : https://prove2.me/theorems/9e46fde3-1649-47ee-9b6d-24c4c73fc760
-- title:
--   Graded Piece Sizes Unipotent Levi Compact Move
-- statement:
--   Definitions and structural lemmas for Graded Piece Sizes Unipotent Levi Compact Move, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GradedPieceSizesUnipotentLeviCompactMove.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.FlagMeas.SizeMove
section LinAlg
variable {n : ℕ}
end LinAlg
variable (I : AutInst)
def crd (v : InfinitePlace I.F) (y : Fin I.n → I.E) : Fin I.n → ℂ := (I.P v)⁻¹ *ᵥ fun l => I.φ v (y l)
end GlobalTheory.FlagMeas.SizeMove


