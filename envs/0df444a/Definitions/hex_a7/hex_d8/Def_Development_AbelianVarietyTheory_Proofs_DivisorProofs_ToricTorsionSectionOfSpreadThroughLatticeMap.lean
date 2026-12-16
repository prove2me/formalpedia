-- Prove2me | Definitions.hex_a7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionSectionOfSpreadThroughLatticeMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionSectionOfSpreadThroughLatticeMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:56:43.016325+00:00
-- url     : https://prove2.me/theorems/a7d8c7f6-7d4c-5022-abd1-a1fa60a7ccb0
-- title:
--   Toric Torsion Section Of Spread Through Lattice Map
-- statement:
--   Definitions and structural lemmas for Toric Torsion Section Of Spread Through Lattice Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricTorsionSectionOfSpreadThroughLatticeMap.lean

import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionSectionEqTorusPointAtClosedPointFielStatement
import Definitions.hex_2a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionPointOfTorusPointAtClosedPointFieldStatement
import Definitions.hex_8b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointSectionAlongSpreadingTraitStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical


