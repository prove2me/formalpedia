-- Prove2me | Definitions.hex_e0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliKFiniteCoefficientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliKFiniteCoefficientStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:11:35.619051+00:00
-- url     : https://prove2.me/theorems/e0232138-a9ba-5fa4-b4f4-4fc5229c281b
-- title:
--   Capelli KFinite Coefficient Statement
-- statement:
--   Definitions and structural lemmas for Capelli KFinite Coefficient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliKFiniteCoefficientStatement.lean

import Mathlib
import Definitions.hex_f3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliKFiniteCoefficient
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


