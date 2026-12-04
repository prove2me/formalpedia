-- Prove2me | solution 2 for GlobalTheory.AdaptedExists.map_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:07:47.695343+00:00
-- url     : https://prove2.me/submissions/61e59884-38f3-4031-a672-d80203870ef1

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
namespace GlobalTheory.AdaptedExists
theorem _root_.solution {E' : Type} [Field E'] [StarRing E'] (φ : E →+* E') (hφ : ∀ x, φ (star x) = star (φ x))
    {k l : Type} (J : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) k E) (B : Matrix (Fin n) l E) :
    (A.map φ)ᴴ * J.map φ * B.map φ = (Aᴴ * J * B).map φ := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_map φ hφ]
end GlobalTheory.AdaptedExists
