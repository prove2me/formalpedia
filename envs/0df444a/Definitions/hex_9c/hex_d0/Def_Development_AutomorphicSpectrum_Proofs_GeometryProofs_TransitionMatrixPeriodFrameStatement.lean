-- Prove2me | Definitions.hex_9c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TransitionMatrixPeriodFrameStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TransitionMatrixPeriodFrameStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:07:15.893229+00:00
-- url     : https://prove2.me/theorems/9cd08475-dd78-5463-bc28-579dbd3808aa
-- title:
--   Transition Matrix Period Frame Statement
-- statement:
--   Definitions and structural lemmas for Transition Matrix Period Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TransitionMatrixPeriodFrameStatement.lean

import Mathlib
import Definitions.hex_3f.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TransitionMatrixPeriodFrame
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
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
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder


