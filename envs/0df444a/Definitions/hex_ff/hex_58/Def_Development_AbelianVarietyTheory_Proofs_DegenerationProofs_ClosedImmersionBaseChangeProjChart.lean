-- Prove2me | Definitions.hex_ff.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionBaseChangeProjChart
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionBaseChangeProjChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:31:33.576396+00:00
-- url     : https://prove2.me/theorems/ff58d041-4de8-5c83-a1e5-9041e41b433f
-- title:
--   Closed Immersion Base Change Proj Chart
-- statement:
--   Definitions and structural lemmas for Closed Immersion Base Change Proj Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosedImmersionBaseChangeProjChart.lean

import Mathlib
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
noncomputable section
namespace GlobalTheory.ZH.RatModel
open GlobalTheory.Points
end GlobalTheory.ZH.RatModel
end


