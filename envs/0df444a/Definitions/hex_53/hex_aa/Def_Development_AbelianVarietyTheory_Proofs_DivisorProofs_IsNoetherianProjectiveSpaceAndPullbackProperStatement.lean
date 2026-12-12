-- Prove2me | Definitions.hex_53.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNoetherianProjectiveSpaceAndPullbackProperStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNoetherianProjectiveSpaceAndPullbackProperStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:53:34.332824+00:00
-- url     : https://prove2.me/theorems/53aaa2d3-200c-5e6b-9c62-b68209f1404d
-- title:
--   Is Noetherian Projective Space And Pullback Proper Statement
-- statement:
--   Definitions and structural lemmas for Is Noetherian Projective Space And Pullback Proper Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNoetherianProjectiveSpaceAndPullbackProperStatement.lean

import Mathlib
import Definitions.hex_1a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNoetherianProjectiveSpaceAndPullbackProper
import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


