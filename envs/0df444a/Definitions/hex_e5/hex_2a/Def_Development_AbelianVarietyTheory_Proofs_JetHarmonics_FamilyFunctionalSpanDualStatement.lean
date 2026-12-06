-- Prove2me | Definitions.hex_e5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalSpanDualStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalSpanDualStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:00:28.330482+00:00
-- url     : https://prove2.me/theorems/e52a96c3-8120-57fa-b7bf-0c7119f530e1
-- title:
--   Family Functional Span Dual Statement
-- statement:
--   Definitions and structural lemmas for Family Functional Span Dual Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilyFunctionalSpanDualStatement.lean

import Mathlib
import Definitions.hex_a9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalSpanDual
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


