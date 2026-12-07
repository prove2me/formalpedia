-- Prove2me | Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:12:29.321604+00:00
-- url     : https://prove2.me/theorems/389861be-b183-5b25-8f3c-dbb88d8a17eb
-- title:
--   Split Induced Representation Hypothesis
-- statement:
--   Definitions and structural lemmas for Split Induced Representation Hypothesis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitInducedRepresentationHypothesis.lean

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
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
namespace GlobalTheory.CompanionTheory.SplitPi
open GlobalTheory.CompanionTheory.SplitRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def one1 (h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![h.val 0 0 / (h.val).det, h.val 0 1; h.val 1 0 / (h.val).det, h.val 1 1]
def cst (c₁ : Fˣ →* ℂˣ) (h : GL (Fin 2) F) : ℂ :=
  ((c₁ (GeneralLinearGroup.det h) : ℂˣ) : ℂ) * mp (GeneralLinearGroup.det h) (1 / 2)
end GlobalTheory.CompanionTheory.SplitPi


