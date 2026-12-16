-- Prove2me | Definitions.hex_86.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoCompCartesianHomValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoCompCartesianHomValuesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:21:20.394431+00:00
-- url     : https://prove2.me/theorems/86a15a29-74cd-5e51-84b9-31f2a8df3c2d
-- title:
--   Exists Mumford Bundle Iso Comp Cartesian Hom Values Statement
-- statement:
--   Definitions and structural lemmas for Exists Mumford Bundle Iso Comp Cartesian Hom Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordBundleIsoCompCartesianHomValuesStatement.lean

import Mathlib
import Definitions.hex_f9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoCompCartesianHomValues
import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetric
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoNormalisedRespectsLaws
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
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
open GlobalTheory.HalfBC GlobalTheory.PrimCocycle


