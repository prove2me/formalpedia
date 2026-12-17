-- Prove2me | Definitions.hex_e9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftGeometricPointOverClosedFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftGeometricPointOverClosedFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:56:28.939955+00:00
-- url     : https://prove2.me/theorems/e91632ba-511a-5a86-b9ac-708a04f7c404
-- title:
--   Lift Geometric Point Over Closed Fibre Statement
-- statement:
--   Definitions and structural lemmas for Lift Geometric Point Over Closed Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftGeometricPointOverClosedFibreStatement.lean

import Mathlib
import Definitions.hex_38.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftGeometricPointOverClosedFibre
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


