-- Prove2me | Definitions.hex_29.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsScalarInUnipotentRadicalDoubleCosetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsScalarInUnipotentRadicalDoubleCosetStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T19:13:06.409448+00:00
-- url     : https://prove2.me/theorems/29f5b23e-11d8-5b7f-8b69-e87c86ab73d8
-- title:
--   Pair Is Scalar In Unipotent Radical Double Coset Statement
-- statement:
--   Definitions and structural lemmas for Pair Is Scalar In Unipotent Radical Double Coset Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PairIsScalarInUnipotentRadicalDoubleCosetStatement.lean

import Mathlib
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsScalarInUnipotentRadicalDoubleCoset
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


