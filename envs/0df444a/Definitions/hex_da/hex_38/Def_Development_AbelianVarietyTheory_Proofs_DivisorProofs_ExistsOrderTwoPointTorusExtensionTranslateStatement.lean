-- Prove2me | Definitions.hex_da.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointTorusExtensionTranslateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointTorusExtensionTranslateStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:49:14.340752+00:00
-- url     : https://prove2.me/theorems/da38f3a1-53f4-5a9f-beaf-b3bb27cde70b
-- title:
--   Exists Order Two Point Torus Extension Translate Statement
-- statement:
--   Definitions and structural lemmas for Exists Order Two Point Torus Extension Translate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoPointTorusExtensionTranslateStatement.lean

import Mathlib
import Definitions.hex_83.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointTorusExtensionTranslate
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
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


