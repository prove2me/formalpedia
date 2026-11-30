-- Prove2me | Definitions.hex_37.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalCoefficientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalCoefficientStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:35:37.864742+00:00
-- url     : https://prove2.me/theorems/37a58ee9-30fa-4b62-bbfe-3595d42ea6c2
-- title:
--   Family Functional Coefficient Statement
-- statement:
--   Definitions and structural lemmas for Family Functional Coefficient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilyFunctionalCoefficientStatement.lean

import Mathlib
import Definitions.hex_80.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyFunctionalCoefficient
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


