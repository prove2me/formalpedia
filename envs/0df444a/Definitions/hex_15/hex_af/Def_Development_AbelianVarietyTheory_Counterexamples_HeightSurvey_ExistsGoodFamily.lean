-- Prove2me | Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:28:49.216056+00:00
-- url     : https://prove2.me/theorems/15af5866-c938-51e5-bb4a-c3d3c4338c64
-- title:
--   Exists Good Family
-- statement:
--   Definitions and structural lemmas for Exists Good Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsGoodFamily.lean

import Mathlib
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.S Matrix
namespace GlobalTheory.DefiniteCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.DefiniteCheck
end


