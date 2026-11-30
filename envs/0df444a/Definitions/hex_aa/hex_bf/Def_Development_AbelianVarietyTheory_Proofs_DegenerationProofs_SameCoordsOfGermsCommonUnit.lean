-- Prove2me | Definitions.hex_aa.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SameCoordsOfGermsCommonUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SameCoordsOfGermsCommonUnit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:11:24.803391+00:00
-- url     : https://prove2.me/theorems/aabf29dd-3c95-5e2d-b96d-9ee503b5539b
-- title:
--   Same Coords Of Germs Common Unit
-- statement:
--   Definitions and structural lemmas for Same Coords Of Germs Common Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SameCoordsOfGermsCommonUnit.lean

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
namespace GlobalTheory.ZH.UFib
end GlobalTheory.ZH.UFib
end


