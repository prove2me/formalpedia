-- Prove2me | Definitions.hex_68.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramInvariantPullbackStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramInvariantPullbackStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:09:08.663129+00:00
-- url     : https://prove2.me/theorems/680e9f9a-d392-5329-acf7-3b644be35631
-- title:
--   Hodge Gram Invariant Pullback Statement
-- statement:
--   Definitions and structural lemmas for Hodge Gram Invariant Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeGramInvariantPullbackStatement.lean

import Mathlib
import Definitions.hex_0b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramInvariantPullback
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


