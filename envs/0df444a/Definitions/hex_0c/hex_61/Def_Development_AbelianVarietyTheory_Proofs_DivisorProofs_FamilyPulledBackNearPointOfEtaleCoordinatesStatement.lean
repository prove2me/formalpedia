-- Prove2me | Definitions.hex_0c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPulledBackNearPointOfEtaleCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPulledBackNearPointOfEtaleCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:03:43.418798+00:00
-- url     : https://prove2.me/theorems/0c6124d2-86d7-5a99-a991-de3eea7c6958
-- title:
--   Family Pulled Back Near Point Of Etale Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Family Pulled Back Near Point Of Etale Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyPulledBackNearPointOfEtaleCoordinatesStatement.lean

import Mathlib
import Definitions.hex_a4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPulledBackNearPointOfEtaleCoordinates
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


