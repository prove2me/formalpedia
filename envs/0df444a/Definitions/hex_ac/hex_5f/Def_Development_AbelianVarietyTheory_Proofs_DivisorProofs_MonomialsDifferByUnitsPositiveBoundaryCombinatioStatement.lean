-- Prove2me | Definitions.hex_ac.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialsDifferByUnitsPositiveBoundaryCombinatioStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialsDifferByUnitsPositiveBoundaryCombinatioStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:25:43.57148+00:00
-- url     : https://prove2.me/theorems/ac5fb888-bd88-5c5d-835a-e3fdd0ab5a08
-- title:
--   Monomials Differ By Units Positive Boundary Combinatio Statement
-- statement:
--   Definitions and structural lemmas for Monomials Differ By Units Positive Boundary Combinatio Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonomialsDifferByUnitsPositiveBoundaryCombinatioStatement.lean

import Mathlib
import Definitions.hex_f3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialsDifferByUnitsPositiveBoundaryCombinatio
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj


