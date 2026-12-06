-- Prove2me | Definitions.hex_0d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageInertiaOfPotentialGoodReductionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageInertiaOfPotentialGoodReductionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:13:45.848211+00:00
-- url     : https://prove2.me/theorems/0dba97e8-8a9a-5898-8b18-59431ba9ce0e
-- title:
--   Finite Image Inertia Of Potential Good Reduction Statement
-- statement:
--   Definitions and structural lemmas for Finite Image Inertia Of Potential Good Reduction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteImageInertiaOfPotentialGoodReductionStatement.lean

import Mathlib
import Definitions.hex_e3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageInertiaOfPotentialGoodReduction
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


