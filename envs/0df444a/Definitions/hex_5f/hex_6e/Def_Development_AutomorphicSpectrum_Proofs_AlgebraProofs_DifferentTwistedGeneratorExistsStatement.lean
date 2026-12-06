-- Prove2me | Definitions.hex_5f.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentTwistedGeneratorExistsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentTwistedGeneratorExistsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:44:09.882481+00:00
-- url     : https://prove2.me/theorems/5f6eb09e-4f71-581e-a2a5-0c0962bf3cb6
-- title:
--   Different Twisted Generator Exists Statement
-- statement:
--   Definitions and structural lemmas for Different Twisted Generator Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DifferentTwistedGeneratorExistsStatement.lean

import Mathlib
import Definitions.hex_f9.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentTwistedGeneratorExists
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


