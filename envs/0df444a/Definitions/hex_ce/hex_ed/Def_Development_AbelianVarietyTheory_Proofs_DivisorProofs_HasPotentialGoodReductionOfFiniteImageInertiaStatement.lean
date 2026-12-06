-- Prove2me | Definitions.hex_ce.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPotentialGoodReductionOfFiniteImageInertiaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPotentialGoodReductionOfFiniteImageInertiaStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:14:39.182616+00:00
-- url     : https://prove2.me/theorems/ceede135-5d70-5aaa-bdd5-a0e34d6da056
-- title:
--   Has Potential Good Reduction Of Finite Image Inertia Statement
-- statement:
--   Definitions and structural lemmas for Has Potential Good Reduction Of Finite Image Inertia Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPotentialGoodReductionOfFiniteImageInertiaStatement.lean

import Mathlib
import Definitions.hex_94.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPotentialGoodReductionOfFiniteImageInertia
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


