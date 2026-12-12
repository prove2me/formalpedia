-- Prove2me | Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfSmoothGeomIrreducibleOverModificatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfSmoothGeomIrreducibleOverModificatio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:20:28.434696+00:00
-- url     : https://prove2.me/theorems/64e7286a-12e3-5638-931a-056019b60441
-- title:
--   Is Integral Of Smooth Geom Irreducible Over Modificatio
-- statement:
--   Definitions and structural lemmas for Is Integral Of Smooth Geom Irreducible Over Modificatio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfSmoothGeomIrreducibleOverModificatio.lean

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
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
namespace GlobalTheory.MumInt
end GlobalTheory.MumInt


