-- Prove2me | Definitions.hex_0a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationTranslateLiftTorusImageEqAdd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationTranslateLiftTorusImageEqAdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:22:29.404745+00:00
-- url     : https://prove2.me/theorems/0ab67f81-b9a8-55f1-932a-136b8d5dd7bb
-- title:
--   Uniformisation Translate Lift Torus Image Eq Add
-- statement:
--   Definitions and structural lemmas for Uniformisation Translate Lift Torus Image Eq Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationTranslateLiftTorusImageEqAdd.lean

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_24.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoUniformisationTranslateOrderTwo
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.MumCmp.Transl
end GlobalTheory.MumCmp.Transl


