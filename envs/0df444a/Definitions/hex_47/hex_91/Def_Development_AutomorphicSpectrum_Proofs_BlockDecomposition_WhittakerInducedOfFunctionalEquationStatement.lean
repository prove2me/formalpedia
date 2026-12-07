-- Prove2me | Definitions.hex_47.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerInducedOfFunctionalEquationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerInducedOfFunctionalEquationStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:37.431588+00:00
-- url     : https://prove2.me/theorems/4791bda9-217e-5900-9481-e12cc3b34174
-- title:
--   Whittaker Induced Of Functional Equation Statement
-- statement:
--   Definitions and structural lemmas for Whittaker Induced Of Functional Equation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerInducedOfFunctionalEquationStatement.lean

import Mathlib
import Definitions.hex_07.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerInducedOfFunctionalEquation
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


