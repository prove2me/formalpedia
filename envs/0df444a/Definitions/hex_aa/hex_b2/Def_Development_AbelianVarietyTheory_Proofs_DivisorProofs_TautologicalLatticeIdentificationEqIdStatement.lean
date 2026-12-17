-- Prove2me | Definitions.hex_aa.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalLatticeIdentificationEqIdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalLatticeIdentificationEqIdStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:33:01.901667+00:00
-- url     : https://prove2.me/theorems/aab24306-b4d6-51e5-bee6-d5df0a83571b
-- title:
--   Tautological Lattice Identification Eq Id Statement
-- statement:
--   Definitions and structural lemmas for Tautological Lattice Identification Eq Id Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalLatticeIdentificationEqIdStatement.lean

import Mathlib
import Definitions.hex_fc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalLatticeIdentificationEqId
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


