-- Prove2me | Definitions.hex_01.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOfRefine
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOfRefine
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:12:09.786295+00:00
-- url     : https://prove2.me/theorems/01604826-da63-5d2a-ad59-2894bd259cb5
-- title:
--   Exists Sec Of Refine
-- statement:
--   Definitions and structural lemmas for Exists Sec Of Refine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSecOfRefine.lean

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


