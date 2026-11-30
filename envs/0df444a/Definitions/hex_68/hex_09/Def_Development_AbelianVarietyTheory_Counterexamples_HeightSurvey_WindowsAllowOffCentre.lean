-- Prove2me | Definitions.hex_68.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_WindowsAllowOffCentre
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_WindowsAllowOffCentre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T20:43:55.667408+00:00
-- url     : https://prove2.me/theorems/68095b64-994e-52cb-b9a5-426cf1452308
-- title:
--   Windows Allow Off Centre
-- statement:
--   Definitions and structural lemmas for Windows Allow Off Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/WindowsAllowOffCentre.lean

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RunCounterexample
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {Q : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
end GlobalTheory.RunCounterexample


