-- Prove2me | Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberChartMatchingAwayFromTwist
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberChartMatchingAwayFromTwist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:34:17.353349+00:00
-- url     : https://prove2.me/theorems/c5a2631e-8f66-57d1-90f8-9c88e94917a0
-- title:
--   Exists Member Chart Matching Away From Twist
-- statement:
--   Definitions and structural lemmas for Exists Member Chart Matching Away From Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemberChartMatchingAwayFromTwist.lean

import Mathlib
import Definitions.hex_e8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsOfLocMv
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_78.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevelTwistTrivialLocalMoveStatement
import Definitions.hex_25.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatchTupleChartMemberChartStatement
import Definitions.hex_33.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointChartMulTwistStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.ChTw
end GlobalTheory.Mem.Col2.TC.ChTw


