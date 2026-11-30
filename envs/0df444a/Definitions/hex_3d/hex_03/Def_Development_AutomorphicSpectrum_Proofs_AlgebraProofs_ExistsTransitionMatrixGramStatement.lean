-- Prove2me | Definitions.hex_3d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTransitionMatrixGramStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTransitionMatrixGramStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:35:47.059612+00:00
-- url     : https://prove2.me/theorems/3d03ede0-dbd1-58f9-b3f6-e9bae0007ebd
-- title:
--   Exists Transition Matrix Gram Statement
-- statement:
--   Definitions and structural lemmas for Exists Transition Matrix Gram Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsTransitionMatrixGramStatement.lean

import Mathlib
import Definitions.hex_4d.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTransitionMatrixGram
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


