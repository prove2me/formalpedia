-- Prove2me | Definitions.hex_71.hex_20.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeilFormulaIntegrableComplexStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeilFormulaIntegrableComplexStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:31:47.024312+00:00
-- url     : https://prove2.me/theorems/71204e95-18aa-4446-bc1f-d35f678b2374
-- title:
--   Weil Formula Integrable Complex Statement
-- statement:
--   Definitions and structural lemmas for Weil Formula Integrable Complex Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeilFormulaIntegrableComplexStatement.lean

import Mathlib
import Definitions.hex_f4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeilFormulaIntegrableComplex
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


