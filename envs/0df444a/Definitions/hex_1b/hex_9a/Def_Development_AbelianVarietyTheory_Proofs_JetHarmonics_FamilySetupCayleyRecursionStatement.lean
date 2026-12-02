-- Prove2me | Definitions.hex_1b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyRecursionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyRecursionStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:46.628658+00:00
-- url     : https://prove2.me/theorems/1b9a48ac-59df-584b-9c26-0261c7edcb92
-- title:
--   Family Setup Cayley Recursion Statement
-- statement:
--   Definitions and structural lemmas for Family Setup Cayley Recursion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupCayleyRecursionStatement.lean

import Mathlib
import Definitions.hex_87.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyRecursion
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


