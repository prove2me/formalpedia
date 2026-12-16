-- Prove2me | Definitions.hex_2a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionPointOfTorusPointAtClosedPointFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionPointOfTorusPointAtClosedPointFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:20:20.157486+00:00
-- url     : https://prove2.me/theorems/2ae8e441-4ac5-50ca-81a5-f0ebe05eb1f6
-- title:
--   Toric Torsion Point Of Torus Point At Closed Point Field Statement
-- statement:
--   Definitions and structural lemmas for Toric Torsion Point Of Torus Point At Closed Point Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricTorsionPointOfTorusPointAtClosedPointFieldStatement.lean

import Mathlib
import Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionPointOfTorusPointAtClosedPointField
import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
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


