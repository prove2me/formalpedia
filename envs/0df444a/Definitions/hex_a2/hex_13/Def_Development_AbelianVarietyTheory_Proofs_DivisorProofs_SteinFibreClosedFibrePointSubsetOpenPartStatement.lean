-- Prove2me | Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinFibreClosedFibrePointSubsetOpenPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinFibreClosedFibrePointSubsetOpenPartStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:24:30.158408+00:00
-- url     : https://prove2.me/theorems/a213b066-4a45-5c77-87fe-634103a81c55
-- title:
--   Stein Fibre Closed Fibre Point Subset Open Part Statement
-- statement:
--   Definitions and structural lemmas for Stein Fibre Closed Fibre Point Subset Open Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SteinFibreClosedFibrePointSubsetOpenPartStatement.lean

import Mathlib
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinFibreClosedFibrePointSubsetOpenPart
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


