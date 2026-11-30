-- Prove2me | Definitions.hex_64.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombination
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombination
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:44:48.21591+00:00
-- url     : https://prove2.me/theorems/64871e98-68da-5490-94f1-eca4b8970c54
-- title:
--   Hodge Gram Linear Combination
-- statement:
--   Definitions and structural lemmas for Hodge Gram Linear Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeGramLinearCombination.lean

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_a7.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GGramComb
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


