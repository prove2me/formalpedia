-- Prove2me | Definitions.hex_09.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriedSectionOfFrameCarriedAlongLiftsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriedSectionOfFrameCarriedAlongLiftsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:15:41.174126+00:00
-- url     : https://prove2.me/theorems/09b12fe8-af4b-5b36-8f9c-2d8fe1b63d80
-- title:
--   Carried Section Of Frame Carried Along Lifts Statement
-- statement:
--   Definitions and structural lemmas for Carried Section Of Frame Carried Along Lifts Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CarriedSectionOfFrameCarriedAlongLiftsStatement.lean

import Mathlib
import Definitions.hex_ba.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriedSectionOfFrameCarriedAlongLifts
import Mathlib
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarriedOver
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


