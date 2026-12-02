-- Prove2me | Definitions.hex_e8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentRecursionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentRecursionStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:00.983406+00:00
-- url     : https://prove2.me/theorems/e8452bf1-5e4c-5d2b-b583-50c22e83a9c8
-- title:
--   Family Setup Moment Recursion Statement
-- statement:
--   Definitions and structural lemmas for Family Setup Moment Recursion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupMomentRecursionStatement.lean

import Mathlib
import Definitions.hex_01.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentRecursion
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


