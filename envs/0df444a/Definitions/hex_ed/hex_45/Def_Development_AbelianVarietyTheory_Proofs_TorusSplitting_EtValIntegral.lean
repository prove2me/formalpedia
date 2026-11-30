-- Prove2me | Definitions.hex_ed.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtValIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtValIntegral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T21:08:22.140792+00:00
-- url     : https://prove2.me/theorems/ed45e5b3-660f-5114-8299-eb085849f859
-- title:
--   Et Val Integral
-- statement:
--   Definitions and structural lemmas for Et Val Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/EtValIntegral.lean

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_6e.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR1ValuedPoints
import Definitions.hex_da.hex_24.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETExSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_4e.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FormAtOfClause
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
namespace GlobalTheory.EtaInt
end GlobalTheory.EtaInt


