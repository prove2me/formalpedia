-- Prove2me | Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T22:11:41.927124+00:00
-- url     : https://prove2.me/theorems/21a02059-ca4d-5805-82b3-76ed84311085
-- title:
--   Weights Of Extension
-- statement:
--   Definitions and structural lemmas for Weights Of Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.SUWt
variable {n : ℕ}
abbrev dgm (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)
end GlobalTheory.SUWt
namespace GlobalTheory.SUWt
variable {n : ℕ}
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end
end GlobalTheory.SUWt
namespace GlobalTheory.SUWt
variable {n : ℕ}
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {m : ℤ} {π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end
end GlobalTheory.SUWt
namespace GlobalTheory.SUWt
variable {n : ℕ}
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {m : ℤ} {π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end
end GlobalTheory.SUWt
namespace GlobalTheory.SUWt
variable {n : ℕ}
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {m : ℤ} {π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end
end GlobalTheory.SUWt


