-- Prove2me | Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedTermPairsSumLeViaRowsGenusMeansStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedTermPairsSumLeViaRowsGenusMeansStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:10:58.32869+00:00
-- url     : https://prove2.me/theorems/31a7c26b-f1dc-5065-ab58-3812ac85d17f
-- title:
--   Weighted Term Pairs Sum Le Via Rows Genus Means Statement
-- statement:
--   Definitions and structural lemmas for Weighted Term Pairs Sum Le Via Rows Genus Means Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightedTermPairsSumLeViaRowsGenusMeansStatement.lean

import Mathlib
import Definitions.hex_7c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedTermPairsSumLeViaRowsGenusMeans
import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar


