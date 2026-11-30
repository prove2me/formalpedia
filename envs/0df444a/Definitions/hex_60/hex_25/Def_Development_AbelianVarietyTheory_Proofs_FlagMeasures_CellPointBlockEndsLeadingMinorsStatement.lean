-- Prove2me | Definitions.hex_60.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellPointBlockEndsLeadingMinorsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellPointBlockEndsLeadingMinorsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:33:10.141095+00:00
-- url     : https://prove2.me/theorems/6025439a-b9b8-51a2-bc1a-ef073d0b4c82
-- title:
--   Cell Point Block Ends Leading Minors Statement
-- statement:
--   Definitions and structural lemmas for Cell Point Block Ends Leading Minors Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CellPointBlockEndsLeadingMinorsStatement.lean

import Mathlib
import Definitions.hex_24.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellPointBlockEndsLeadingMinors
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal


