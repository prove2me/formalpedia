-- Prove2me | Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
-- name    : Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:49:50.024289+00:00
-- url     : https://prove2.me/theorems/9feb7497-9a3b-4d35-96a6-c53428196ad5
-- title:
--   Gram Mat
-- statement:
--   Definitions and structural lemmas for Gram Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/GramMat.lean

import Mathlib
import Definitions.hex_19.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Slopes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.Lines
open NumberField TensorProduct GroundTheory.Heights₂.Heights
noncomputable section
def gramMat {L : Type} [Field L] [NumberField L] (B : HermitianBundle.{0} L) (σ : L →+* ℂ) {i : ℕ}
    (f : Fin i → B.carrier) : Matrix (Fin i) (Fin i) ℂ :=
  Matrix.of fun a b => (B.metric.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] f a) ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] f b)
end
end GlobalTheory.CompanionTheory.Ar.Lines


