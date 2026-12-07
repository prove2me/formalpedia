-- Prove2me | Definitions.hex_f1.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormBallIntegralVanishesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormBallIntegralVanishesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:45:27.307193+00:00
-- url     : https://prove2.me/theorems/f1eb1953-4172-5c39-bea3-383b7bfd6391
-- title:
--   Non Norm Ball Integral Vanishes Statement
-- statement:
--   Definitions and structural lemmas for Non Norm Ball Integral Vanishes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormBallIntegralVanishesStatement.lean

import Mathlib
import Definitions.hex_36.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormBallIntegralVanishes
import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel


