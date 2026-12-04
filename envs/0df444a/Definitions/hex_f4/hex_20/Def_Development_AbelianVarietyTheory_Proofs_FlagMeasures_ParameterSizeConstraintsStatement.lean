-- Prove2me | Definitions.hex_f4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ParameterSizeConstraintsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ParameterSizeConstraintsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:05:30.765069+00:00
-- url     : https://prove2.me/theorems/f420180d-eff0-5963-8940-e9bb4881e4c5
-- title:
--   Parameter Size Constraints Statement
-- statement:
--   Definitions and structural lemmas for Parameter Size Constraints Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ParameterSizeConstraintsStatement.lean

import Mathlib
import Definitions.hex_7c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ParameterSizeConstraints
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


