-- Prove2me | Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionSectionEqTorusPointAtClosedPointFielStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionSectionEqTorusPointAtClosedPointFielStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:20:30.398776+00:00
-- url     : https://prove2.me/theorems/bbe95071-4891-5489-91d2-9fb3ce3b10da
-- title:
--   Toric Torsion Section Eq Torus Point At Closed Point Fiel Statement
-- statement:
--   Definitions and structural lemmas for Toric Torsion Section Eq Torus Point At Closed Point Fiel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricTorsionSectionEqTorusPointAtClosedPointFielStatement.lean

import Mathlib
import Definitions.hex_86.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionSectionEqTorusPointAtClosedPointFiel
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


