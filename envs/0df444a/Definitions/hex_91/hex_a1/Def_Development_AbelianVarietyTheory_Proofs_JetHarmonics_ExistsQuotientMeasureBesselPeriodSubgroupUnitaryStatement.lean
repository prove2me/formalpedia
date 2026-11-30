-- Prove2me | Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureBesselPeriodSubgroupUnitaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureBesselPeriodSubgroupUnitaryStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:30:00.789277+00:00
-- url     : https://prove2.me/theorems/91a1fb32-bfc7-44dc-8d45-78ed6b97bfdb
-- title:
--   Exists Quotient Measure Bessel Period Subgroup Unitary Statement
-- statement:
--   Definitions and structural lemmas for Exists Quotient Measure Bessel Period Subgroup Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsQuotientMeasureBesselPeriodSubgroupUnitaryStatement.lean

import Mathlib
import Definitions.hex_09.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureBesselPeriodSubgroupUnitary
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


