-- Prove2me | Definitions.hex_97.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GeZeroOfIsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GeZeroOfIsIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:53:51.545651+00:00
-- url     : https://prove2.me/theorems/97ed805e-6e22-4fac-a657-1bb21264c403
-- title:
--   Ge Zero Of Is Integral
-- statement:
--   Definitions and structural lemmas for Ge Zero Of Is Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/GeZeroOfIsIntegral.lean

import Mathlib
import Definitions.hex_d4.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_HostTraceIdentity
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_d6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EigenvectorMemSpanBlockOfBasis
import Definitions.hex_7b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SaturatedBlocksSummand
import Definitions.hex_7d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_VVAlgebraMapNonnegDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj Formalism.L2.FormalSeriesBounds NumberField
namespace GlobalTheory.LabelledDirections
end GlobalTheory.LabelledDirections


