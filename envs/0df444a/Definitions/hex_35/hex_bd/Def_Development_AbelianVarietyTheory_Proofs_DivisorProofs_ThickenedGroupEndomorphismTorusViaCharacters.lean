-- Prove2me | Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickenedGroupEndomorphismTorusViaCharacters
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickenedGroupEndomorphismTorusViaCharacters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:32:24.763833+00:00
-- url     : https://prove2.me/theorems/35bd9a8c-09eb-5170-aa16-091a8e62a7e7
-- title:
--   Thickened Group Endomorphism Torus Via Characters
-- statement:
--   Definitions and structural lemmas for Thickened Group Endomorphism Torus Via Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickenedGroupEndomorphismTorusViaCharacters.lean

import Mathlib
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearIffIsOLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum.EndThick
noncomputable section
namespace GlobalTheory.Mum.EndThick
open GlobalTheory.TorusCoord GlobalTheory.OLinearCompare
end GlobalTheory.Mum.EndThick


