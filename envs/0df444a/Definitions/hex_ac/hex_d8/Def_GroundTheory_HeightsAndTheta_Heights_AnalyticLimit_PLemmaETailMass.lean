-- Prove2me | Definitions.hex_ac.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailMass
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailMass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:06:45.110238+00:00
-- url     : https://prove2.me/theorems/acd89644-5b6c-5cdc-b84a-acc97c7da6f2
-- title:
--   PLemma ETail Mass
-- statement:
--   Definitions and structural lemmas for PLemma ETail Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailMass.lean

import Mathlib
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_68.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETrunc
import Definitions.hex_bb.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncMass
import Definitions.hex_57.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh)
end GroundTheory.Heights₂.Heights.AnalyticLimit


