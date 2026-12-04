-- Prove2me | Definitions.hex_2a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupremumConstantLogBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupremumConstantLogBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:05:33.369602+00:00
-- url     : https://prove2.me/theorems/2af9bf03-1615-560e-b61f-4003c6281407
-- title:
--   Supremum Constant Log Bound Statement
-- statement:
--   Definitions and structural lemmas for Supremum Constant Log Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupremumConstantLogBoundStatement.lean

import Mathlib
import Definitions.hex_fe.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupremumConstantLogBound
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal


