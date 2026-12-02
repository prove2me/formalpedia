-- Prove2me | Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentClosureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentClosureStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:22:16.193589+00:00
-- url     : https://prove2.me/theorems/674dde20-7004-5297-9f7c-37738222e74e
-- title:
--   Family Setup Moment Closure Statement
-- statement:
--   Definitions and structural lemmas for Family Setup Moment Closure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupMomentClosureStatement.lean

import Mathlib
import Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentClosure
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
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


