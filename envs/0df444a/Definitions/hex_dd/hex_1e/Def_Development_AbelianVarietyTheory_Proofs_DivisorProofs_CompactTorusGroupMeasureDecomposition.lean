-- Prove2me | Definitions.hex_dd.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusGroupMeasureDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusGroupMeasureDecomposition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:22:56.567829+00:00
-- url     : https://prove2.me/theorems/dd1eadcc-0c23-54eb-b5f6-486315919f19
-- title:
--   Compact Torus Group Measure Decomposition
-- statement:
--   Definitions and structural lemmas for Compact Torus Group Measure Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusGroupMeasureDecomposition.lean

import Mathlib
import Definitions.hex_50.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibration
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_18.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientIntegrationStatement
import Definitions.hex_c2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientInvarianceStatement
import Definitions.hex_9d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientUnfoldingStatement
import Definitions.hex_ce.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientFubiniStatement
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientMeasureStatement
import Definitions.hex_38.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientEquivarianceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace GlobalTheory.ParabolicCoord
end GlobalTheory.ParabolicCoord


