-- Prove2me | Definitions.hex_fe.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoAdditiveCubicalStructureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoAdditiveCubicalStructureStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:55:48.554083+00:00
-- url     : https://prove2.me/theorems/fe79dbd0-b683-5a1e-94f1-597021376fac
-- title:
--   Mumford Bundle Iso Additive Cubical Structure Statement
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Iso Additive Cubical Structure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleIsoAdditiveCubicalStructureStatement.lean

import Mathlib
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoAdditiveCubicalStructure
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


