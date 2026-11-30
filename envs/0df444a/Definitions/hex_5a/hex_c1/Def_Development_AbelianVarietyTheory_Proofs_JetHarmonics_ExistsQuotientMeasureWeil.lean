-- Prove2me | Definitions.hex_5a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureWeil
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureWeil
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:59:07.722347+00:00
-- url     : https://prove2.me/theorems/5ac1c034-8816-5d6c-b425-c50c1cd8e91a
-- title:
--   Exists Quotient Measure Weil
-- statement:
--   Definitions and structural lemmas for Exists Quotient Measure Weil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsQuotientMeasureWeil.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_4d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroupStatement
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoffStatement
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
namespace GlobalTheory.QuotWeil
end GlobalTheory.QuotWeil


