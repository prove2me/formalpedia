-- Prove2me | Definitions.hex_41.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsEEOfSpanWeightSpaces
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsEEOfSpanWeightSpaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:54:13.904927+00:00
-- url     : https://prove2.me/theorems/4118ee5a-0ffb-49b1-beb7-e31c41789e4f
-- title:
--   Is EEOf Span Weight Spaces
-- statement:
--   Definitions and structural lemmas for Is EEOf Span Weight Spaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsEEOfSpanWeightSpaces.lean

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
namespace GlobalTheory.ZH
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
end GlobalTheory.ZH


