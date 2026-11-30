-- Prove2me | Definitions.hex_e1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableOnMinorFinStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableOnMinorFinStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:22:15.907662+00:00
-- url     : https://prove2.me/theorems/e168a84b-6b70-538d-8e0e-d5b0536eeced
-- title:
--   Integrable On Minor Fin Statement
-- statement:
--   Definitions and structural lemmas for Integrable On Minor Fin Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegrableOnMinorFinStatement.lean

import Mathlib
import Definitions.hex_99.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableOnMinorFin
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical


