-- Prove2me | Definitions.hex_f9.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2QuadraticWhittakerStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2QuadraticWhittakerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:17.807721+00:00
-- url     : https://prove2.me/theorems/f95d3d82-9a01-5546-8142-bb86b01c5957
-- title:
--   Tempered Bound GL2 Quadratic Whittaker Statement
-- statement:
--   Definitions and structural lemmas for Tempered Bound GL2 Quadratic Whittaker Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedBoundGL2QuadraticWhittakerStatement.lean

import Mathlib
import Definitions.hex_de.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2QuadraticWhittaker
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol


