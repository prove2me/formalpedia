-- Prove2me | Definitions.hex_33.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralOfRegularAtAllTraitsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralOfRegularAtAllTraitsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:01:16.701866+00:00
-- url     : https://prove2.me/theorems/33b3b1b1-2874-58b5-a0d2-e23a18fcc44b
-- title:
--   Locally Integral Of Regular At All Traits Statement
-- statement:
--   Definitions and structural lemmas for Locally Integral Of Regular At All Traits Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyIntegralOfRegularAtAllTraitsStatement.lean

import Mathlib
import Definitions.hex_74.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralOfRegularAtAllTraits
import Definitions.hex_5f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfCompEq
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


