-- Prove2me | Definitions.hex_cd.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentralCharacterHypothesis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentralCharacterHypothesis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:51.276413+00:00
-- url     : https://prove2.me/theorems/cd98a628-58a3-5e9f-a840-bcbc165b5ba7
-- title:
--   Split Central Character Hypothesis
-- statement:
--   Definitions and structural lemmas for Split Central Character Hypothesis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentralCharacterHypothesis.lean

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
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
namespace GlobalTheory.CompanionTheory.SplitCentre
open GlobalTheory.CompanionTheory.SplitRep GlobalTheory.CompanionTheory.SplitPi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def torusInt (c₁ c₂ : Fˣ →* ℂˣ) (Ψ : F × F → ℂ) : ℂ :=
  ∫ u : Fˣ, Ψ ((u : F), ((u⁻¹ : Fˣ) : F)) * ((c₁ u : ℂˣ) : ℂ) * (((c₂ u)⁻¹ : ℂˣ) : ℂ) ∂multHaar F
end GlobalTheory.CompanionTheory.SplitCentre


