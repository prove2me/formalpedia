-- Prove2me | Definitions.hex_e4.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicNormTransitionDetOne
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicNormTransitionDetOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:36:03.001901+00:00
-- url     : https://prove2.me/theorems/e475b40a-f4e9-56d9-8a84-817ddac19063
-- title:
--   Padic Norm Transition Det One
-- statement:
--   Definitions and structural lemmas for Padic Norm Transition Det One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicNormTransitionDetOne.lean

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_4e.hex_98.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTransUnit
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


