-- Prove2me | Definitions.hex_eb.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameOpenStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameOpenStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:48:46.942106+00:00
-- url     : https://prove2.me/theorems/eb6fc05c-ab96-51f3-acbf-ed89dd5cd017
-- title:
--   Cm Pack Pure Frame Open Statement
-- statement:
--   Definitions and structural lemmas for Cm Pack Pure Frame Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackPureFrameOpenStatement.lean

import Mathlib
import Definitions.hex_61.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameOpen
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


