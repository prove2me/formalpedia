-- Prove2me | Definitions.hex_6e.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDetLogNormStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDetLogNormStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:49:14.129945+00:00
-- url     : https://prove2.me/theorems/6ee33222-c9f3-535b-9ef9-3a87b0f37fdd
-- title:
--   Local Basis Gram Det Log Norm Statement
-- statement:
--   Definitions and structural lemmas for Local Basis Gram Det Log Norm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocalBasisGramDetLogNormStatement.lean

import Mathlib
import Definitions.hex_ac.hex_90.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDetLogNorm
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


