-- Prove2me | Definitions.hex_fd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreconnectedClosedFibreProperCompleteLocalNoetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreconnectedClosedFibreProperCompleteLocalNoetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:40:57.371672+00:00
-- url     : https://prove2.me/theorems/fd6a2e6f-f324-5340-8fde-52f175bb811c
-- title:
--   Is Preconnected Closed Fibre Proper Complete Local Noet Statement
-- statement:
--   Definitions and structural lemmas for Is Preconnected Closed Fibre Proper Complete Local Noet Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPreconnectedClosedFibreProperCompleteLocalNoetStatement.lean

import Mathlib
import Definitions.hex_8a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreconnectedClosedFibreProperCompleteLocalNoet
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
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


