-- Prove2me | Definitions.hex_6e.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionCmValueStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionCmValueStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:38:26.440008+00:00
-- url     : https://prove2.me/theorems/6e51d9e7-3820-561c-9e7b-16dff1e21890
-- title:
--   Frame Function Cm Value Statement
-- statement:
--   Definitions and structural lemmas for Frame Function Cm Value Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameFunctionCmValueStatement.lean

import Mathlib
import Definitions.hex_8f.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionCmValue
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


