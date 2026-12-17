-- Prove2me | Definitions.hex_7f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelHodgeRelayStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelHodgeRelayStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:52:54.673353+00:00
-- url     : https://prove2.me/theorems/7f7b2553-ad6b-5057-a50a-0c7f582eece3
-- title:
--   Arith Variety Model Hodge Relay Statement
-- statement:
--   Definitions and structural lemmas for Arith Variety Model Hodge Relay Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyModelHodgeRelayStatement.lean

import Mathlib
import Definitions.hex_c4.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelHodgeRelay
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT


