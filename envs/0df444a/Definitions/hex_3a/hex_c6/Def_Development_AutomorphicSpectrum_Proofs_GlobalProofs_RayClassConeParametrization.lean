-- Prove2me | Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:18:00.112479+00:00
-- url     : https://prove2.me/theorems/3ac6b326-d578-452b-9ab8-2a26a08a941c
-- title:
--   Ray Class Cone Parametrization
-- statement:
--   Definitions and structural lemmas for Ray Class Cone Parametrization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
def RayPoint (𝔣 𝔟 : Ideal (𝓞 F)) (ξ : 𝓞 F) : Prop := ξ ∈ 𝔟 ∧ ξ - 1 ∈ 𝔣 ∧ TotPos F (ξ : F)
def coneBox (𝔣 𝔟 : Ideal (𝓞 F)) {r : ℕ} (w : Fin r → 𝓞 F) : Set (𝓞 F) :=
  {y | RayPoint 𝔣 𝔟 y ∧ ∃ t : Fin r → ℚ, (∀ i, 0 < t i ∧ t i ≤ 1) ∧ (y : F) = ∑ i, (t i : F) * (w i : F)}
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani


