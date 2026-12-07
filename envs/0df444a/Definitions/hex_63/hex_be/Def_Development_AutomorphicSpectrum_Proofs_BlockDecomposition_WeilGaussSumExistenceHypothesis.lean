-- Prove2me | Definitions.hex_63.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussSumExistenceHypothesis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussSumExistenceHypothesis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:09.578982+00:00
-- url     : https://prove2.me/theorems/63be0c21-5d51-5cde-ad93-1f08e666b7e3
-- title:
--   Weil Gauss Sum Existence Hypothesis
-- statement:
--   Definitions and structural lemmas for Weil Gauss Sum Existence Hypothesis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussSumExistenceHypothesis.lean

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormIntegralFourierFactorizationStatement
import Definitions.hex_0a.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralStabilizesStatement
import Definitions.hex_a4.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScalingStatement
import Definitions.hex_f1.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormBallIntegralVanishesStatement
import Definitions.hex_e1.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormGaussIntegralSignStatement
import Definitions.hex_07.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormWeilConstantValueStatement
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
noncomputable section
namespace GlobalTheory.CompanionTheory.WGaussEx
end GlobalTheory.CompanionTheory.WGaussEx


