-- Prove2me | Definitions.hex_ef.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureWeilStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureWeilStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:01:18.786945+00:00
-- url     : https://prove2.me/theorems/ef9ec342-03f3-58c8-9ed6-fbff002d9478
-- title:
--   Exists Quotient Measure Weil Statement
-- statement:
--   Definitions and structural lemmas for Exists Quotient Measure Weil Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsQuotientMeasureWeilStatement.lean

import Mathlib
import Definitions.hex_5a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureWeil
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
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


