-- Prove2me | Definitions.hex_a4.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScalingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScalingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:47.327906+00:00
-- url     : https://prove2.me/theorems/a421abca-9677-5f9d-9ffd-123621fce8fa
-- title:
--   Norm Form Ball Integral Scaling Statement
-- statement:
--   Definitions and structural lemmas for Norm Form Ball Integral Scaling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormFormBallIntegralScalingStatement.lean

import Mathlib
import Definitions.hex_93.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScaling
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


