-- Prove2me | Definitions.hex_19.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:37.028001+00:00
-- url     : https://prove2.me/theorems/19c0fabe-0a51-5eb6-8da9-8b4d3ec87f7c
-- title:
--   Iwasawa Integral Right Translate Invariant
-- statement:
--   Definitions and structural lemmas for Iwasawa Integral Right Translate Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaIntegralRightTranslateInvariant.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.RInvL
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
open Classical in

def rat (h : GL (Fin 2) F) : F :=
  if h.val 1 1 ≠ 0 then h.val 0 1 / h.val 1 1 else h.val 0 0 / h.val 1 0
def th (ψ : AddChar F Circle) (h : GL (Fin 2) F) : ENNReal :=
  (selfDualMeasure ψ (𝒪[F] : Set F))⁻¹ * (𝒪[F] : Set F).indicator 1 (rat h)
end Loc
end GlobalTheory.CompanionTheory.RInvL


