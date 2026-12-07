-- Prove2me | Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:06:14.514484+00:00
-- url     : https://prove2.me/theorems/76027b1a-adf5-562c-be18-5b5f2c3db51b
-- title:
--   Weil Representation Hypothesis
-- statement:
--   Definitions and structural lemmas for Weil Representation Hypothesis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationHypothesis.lean

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWMulN
import Definitions.hex_04.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompUnitMul
import Definitions.hex_f3.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationWhittakerHypothesisStatement
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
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
namespace GlobalTheory.CompanionTheory.GL2LocalData.WRepProof
def RightRule {F X : Type} [Field F] (R : Matrix (Fin 2) (Fin 2) F → X → X) (S : Set X)
    (h : Matrix (Fin 2) (Fin 2) F) : Prop :=
  h.det = 1 ∧ ∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 → ∀ Φ ∈ S, R (g * h) Φ = R g (R h Φ)
end GlobalTheory.CompanionTheory.GL2LocalData.WRepProof


