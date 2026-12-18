-- Prove2me | Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferencePeriodIntegralBundlePointsOfOverColumns
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferencePeriodIntegralBundlePointsOfOverColumns
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:59:22.344509+00:00
-- url     : https://prove2.me/theorems/dce2ba7b-aa6d-5184-9bef-4147d8fabfa3
-- title:
--   Reference Period Integral Bundle Points Of Over Columns
-- statement:
--   Definitions and structural lemmas for Reference Period Integral Bundle Points Of Over Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ReferencePeriodIntegralBundlePointsOfOverColumns.lean

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodAdmissibleOfIntegralPeriodRowsStatement
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PropertyAtConstructedPointsOfTrueColumnsViewStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar


