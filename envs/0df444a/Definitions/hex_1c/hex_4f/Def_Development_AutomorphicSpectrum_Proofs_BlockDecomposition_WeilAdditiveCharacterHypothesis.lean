-- Prove2me | Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:12.813386+00:00
-- url     : https://prove2.me/theorems/1c4f792a-4ba1-5a86-8811-05cf42dda2ad
-- title:
--   Weil Additive Character Hypothesis
-- statement:
--   Definitions and structural lemmas for Weil Additive Character Hypothesis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilAdditiveCharacterHypothesis.lean

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.WeilPsi
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end
end GlobalTheory.CompanionTheory.WeilPsi


