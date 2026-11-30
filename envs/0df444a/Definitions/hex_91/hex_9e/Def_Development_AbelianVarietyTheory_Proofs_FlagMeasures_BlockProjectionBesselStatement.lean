-- Prove2me | Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBesselStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBesselStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T04:27:27.913144+00:00
-- url     : https://prove2.me/theorems/919e73d7-99ea-5b94-9a69-95a53929dc04
-- title:
--   Block Projection Bessel Statement
-- statement:
--   Definitions and structural lemmas for Block Projection Bessel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockProjectionBesselStatement.lean

import Mathlib
import Definitions.hex_ce.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBessel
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


