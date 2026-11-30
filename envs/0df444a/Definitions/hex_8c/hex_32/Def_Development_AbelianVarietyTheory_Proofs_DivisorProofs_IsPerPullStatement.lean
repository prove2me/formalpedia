-- Prove2me | Definitions.hex_8c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerPullStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerPullStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:28:47.065495+00:00
-- url     : https://prove2.me/theorems/8c329714-8a77-5871-8825-f881e255fa7d
-- title:
--   Is Per Pull Statement
-- statement:
--   Definitions and structural lemmas for Is Per Pull Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPerPullStatement.lean

import Mathlib
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerPull
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


