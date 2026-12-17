-- Prove2me | Definitions.hex_6c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSiegelFibreEqLevelSectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSiegelFibreEqLevelSectionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:48:32.676573+00:00
-- url     : https://prove2.me/theorems/6ccc1d02-f6e7-535c-bad3-5a85e6fd76b0
-- title:
--   Torsion Point Siegel Fibre Eq Level Section Statement
-- statement:
--   Definitions and structural lemmas for Torsion Point Siegel Fibre Eq Level Section Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointSiegelFibreEqLevelSectionStatement.lean

import Mathlib
import Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSiegelFibreEqLevelSection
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


