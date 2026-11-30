-- Prove2me | Definitions.hex_45.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupportStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupportStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T04:06:15.806275+00:00
-- url     : https://prove2.me/theorems/452091b1-7193-5561-8f92-fb22109b5b22
-- title:
--   Cell Data Support Statement
-- statement:
--   Definitions and structural lemmas for Cell Data Support Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CellDataSupportStatement.lean

import Mathlib
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


