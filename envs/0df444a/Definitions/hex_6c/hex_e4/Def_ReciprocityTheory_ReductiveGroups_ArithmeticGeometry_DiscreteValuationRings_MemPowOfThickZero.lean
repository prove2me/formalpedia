-- Prove2me | Definitions.hex_6c.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_MemPowOfThickZero
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_MemPowOfThickZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T07:24:15.734164+00:00
-- url     : https://prove2.me/theorems/6ce4bf20-aab2-5891-a5b8-6631befc2480
-- title:
--   Mem Pow Of Thick Zero
-- statement:
--   Definitions and structural lemmas for Mem Pow Of Thick Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/MemPowOfThickZero.lean

import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
end ReciprocityTheory.ChartRestriction.G.DVR


