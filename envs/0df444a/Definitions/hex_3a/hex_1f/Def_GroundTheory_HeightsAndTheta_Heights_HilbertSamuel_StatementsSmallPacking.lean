-- Prove2me | Definitions.hex_3a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallPacking
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallPacking
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:52:59.406052+00:00
-- url     : https://prove2.me/theorems/3a1fbd0c-483d-5631-a078-cac1d16be7df
-- title:
--   Statements Small Packing
-- statement:
--   Definitions and structural lemmas for Statements Small Packing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSmallPacking.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def SmallPacking.Statement : Prop := PackingStatement
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


