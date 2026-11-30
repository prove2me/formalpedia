-- Prove2me | Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:06:16.273292+00:00
-- url     : https://prove2.me/theorems/e82af6d0-1cc2-47d0-8592-e842209f6b5c
-- title:
--   Is Canon Gauge Map FB
-- statement:
--   Definitions and structural lemmas for Is Canon Gauge Map FB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/IsCanonGaugeMapFB.lean

import Mathlib
import Definitions.hex_d4.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_HostTraceIdentity
import Definitions.hex_98.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqZeroOrSingleOfDegreeLeOne
import Definitions.hex_7d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_VVAlgebraMapNonnegDvr
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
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
namespace GlobalTheory.ChartBaseChange
end GlobalTheory.ChartBaseChange


