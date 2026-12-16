-- Prove2me | Definitions.hex_da.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeHeightStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeHeightStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:07:34.294732+00:00
-- url     : https://prove2.me/theorems/da428d76-d7a5-5037-9113-227ee55029dc
-- title:
--   Arith Variety Hodge Prime Height Statement
-- statement:
--   Definitions and structural lemmas for Arith Variety Hodge Prime Height Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeHeightStatement.lean

import Mathlib
import Definitions.hex_26.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeHeight
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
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


