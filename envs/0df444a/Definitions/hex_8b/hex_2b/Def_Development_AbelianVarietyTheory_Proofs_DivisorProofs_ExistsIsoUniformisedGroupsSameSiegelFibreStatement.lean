-- Prove2me | Definitions.hex_8b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoUniformisedGroupsSameSiegelFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoUniformisedGroupsSameSiegelFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:28:47.1152+00:00
-- url     : https://prove2.me/theorems/8b2b6092-a1c4-5586-82d1-9feb156da458
-- title:
--   Exists Iso Uniformised Groups Same Siegel Fibre Statement
-- statement:
--   Definitions and structural lemmas for Exists Iso Uniformised Groups Same Siegel Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoUniformisedGroupsSameSiegelFibreStatement.lean

import Mathlib
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoUniformisedGroupsSameSiegelFibre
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


