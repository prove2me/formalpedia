-- Prove2me | Definitions.hex_5e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaLiftOfPurelyInseparableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaLiftOfPurelyInseparableStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T19:01:20.928682+00:00
-- url     : https://prove2.me/theorems/5e1556aa-70d7-5053-abff-25dea3946d9e
-- title:
--   Inertia Lift Of Purely Inseparable Statement
-- statement:
--   Definitions and structural lemmas for Inertia Lift Of Purely Inseparable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaLiftOfPurelyInseparableStatement.lean

import Mathlib
import Definitions.hex_75.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaLiftOfPurelyInseparable
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory


