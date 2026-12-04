-- Prove2me | Definitions.hex_95.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfCharsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfCharsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:31:16.439901+00:00
-- url     : https://prove2.me/theorems/952470c7-f23e-5e08-8928-6caf4b333410
-- title:
--   Exists Anti Involution Of Chars Statement
-- statement:
--   Definitions and structural lemmas for Exists Anti Involution Of Chars Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiInvolutionOfCharsStatement.lean

import Mathlib
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial


