-- Prove2me | Definitions.hex_99.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableOnMinorFin
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableOnMinorFin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:09:13.919201+00:00
-- url     : https://prove2.me/theorems/998aeeb0-7a44-5cb6-aa97-7f67824331c5
-- title:
--   Integrable On Minor Fin
-- statement:
--   Definitions and structural lemmas for Integrable On Minor Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegrableOnMinorFin.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LintegralMulRight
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
namespace GlobalTheory.MinorInt
end GlobalTheory.MinorInt


