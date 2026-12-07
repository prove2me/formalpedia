-- Prove2me | Definitions.hex_2f.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCentralCharacterHypothesis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCentralCharacterHypothesis
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:52.445959+00:00
-- url     : https://prove2.me/theorems/2f24aab6-890a-5419-a5cb-db45a8b62085
-- title:
--   Weil Central Character Hypothesis
-- statement:
--   Definitions and structural lemmas for Weil Central Character Hypothesis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilCentralCharacterHypothesis.lean

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_04.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompUnitMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilCentral
end GlobalTheory.CompanionTheory.WeilCentral


