-- Prove2me | Definitions.hex_e2.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T06:47:40.21182+00:00
-- url     : https://prove2.me/theorems/e2d5ea7c-ce4c-5ee2-b2ec-cf3b820c9042
-- title:
--   Cm Pack Pure Frame Statement
-- statement:
--   Definitions and structural lemmas for Cm Pack Pure Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackPureFrameStatement.lean

import Mathlib
import Definitions.hex_7d.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrame
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder


