-- Prove2me | Definitions.hex_0a.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralStabilizesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralStabilizesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:13.865544+00:00
-- url     : https://prove2.me/theorems/0ab682e4-4477-5855-85ce-e79a43857bdb
-- title:
--   Norm Form Ball Integral Stabilizes Statement
-- statement:
--   Definitions and structural lemmas for Norm Form Ball Integral Stabilizes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormFormBallIntegralStabilizesStatement.lean

import Mathlib
import Definitions.hex_72.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralStabilizes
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


