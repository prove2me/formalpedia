-- Prove2me | Definitions.hex_b2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumInsertKilledCoordinateCompStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumInsertKilledCoordinateCompStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:38:46.919913+00:00
-- url     : https://prove2.me/theorems/b20643c3-9197-5a26-9c76-297373a7d3fa
-- title:
--   Partial Sum Insert Killed Coordinate Comp Statement
-- statement:
--   Definitions and structural lemmas for Partial Sum Insert Killed Coordinate Comp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialSumInsertKilledCoordinateCompStatement.lean

import Mathlib
import Definitions.hex_8f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumInsertKilledCoordinateComp
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd


