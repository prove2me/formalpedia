-- Prove2me | Definitions.hex_d1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecializationClosedInAffineNeighbourhoodStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecializationClosedInAffineNeighbourhoodStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:56:07.509292+00:00
-- url     : https://prove2.me/theorems/d1877fec-7e32-5c65-a82b-8e03fc1b27a3
-- title:
--   Exists Specialization Closed In Affine Neighbourhood Statement
-- statement:
--   Definitions and structural lemmas for Exists Specialization Closed In Affine Neighbourhood Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpecializationClosedInAffineNeighbourhoodStatement.lean

import Mathlib
import Definitions.hex_32.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecializationClosedInAffineNeighbourhood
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


