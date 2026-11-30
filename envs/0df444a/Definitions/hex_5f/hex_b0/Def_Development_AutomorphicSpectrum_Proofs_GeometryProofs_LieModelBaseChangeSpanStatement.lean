-- Prove2me | Definitions.hex_5f.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpanStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpanStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:28:58.459146+00:00
-- url     : https://prove2.me/theorems/5fb0e86d-cb4a-55c1-af0a-af542ed765c3
-- title:
--   Lie Model Base Change Span Statement
-- statement:
--   Definitions and structural lemmas for Lie Model Base Change Span Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelBaseChangeSpanStatement.lean

import Mathlib
import Definitions.hex_1d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpan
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


