-- Prove2me | Definitions.hex_99.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoCartesianSquareTrivialFirstAxisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoCartesianSquareTrivialFirstAxisStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:41:07.493552+00:00
-- url     : https://prove2.me/theorems/994eb48d-e99d-5ef6-a66e-2b5c34cf769f
-- title:
--   Mumford Bundle Iso Cartesian Square Trivial First Axis Statement
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Iso Cartesian Square Trivial First Axis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleIsoCartesianSquareTrivialFirstAxisStatement.lean

import Mathlib
import Definitions.hex_26.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoCartesianSquareTrivialFirstAxis
import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoNormalisedRespectsLaws
import Definitions.hex_01.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoValueOneOriginPolarised
import Definitions.hex_b7.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoValueOneZeroFirstFactor
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetric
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


