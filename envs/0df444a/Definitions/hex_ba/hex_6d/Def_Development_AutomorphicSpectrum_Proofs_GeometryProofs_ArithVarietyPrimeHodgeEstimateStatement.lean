-- Prove2me | Definitions.hex_ba.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeEstimateStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeEstimateStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:07:09.265147+00:00
-- url     : https://prove2.me/theorems/ba6d6b35-ae95-5733-a01e-fad04ba846c2
-- title:
--   Arith Variety Prime Hodge Estimate Statement
-- statement:
--   Definitions and structural lemmas for Arith Variety Prime Hodge Estimate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyPrimeHodgeEstimateStatement.lean

import Mathlib
import Definitions.hex_91.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeEstimate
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


