-- Prove2me | solution 1 for GlobalTheory.AdaptedExists.gram_swap
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T08:34:48.68107+00:00
-- url     : https://prove2.me/submissions/cbb64e2d-7ec1-4492-b55d-4a48bdf5ce32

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
theorem solution {k l : Type} [Fintype k] [Fintype l] {J : Matrix (Fin n) (Fin n) E} (hJ : Jᴴ = J)
    (A : Matrix (Fin n) k E) (B : Matrix (Fin n) l E) : Bᴴ * J * A = (Aᴴ * J * B)ᴴ := by
  simp [Matrix.conjTranspose_mul, hJ, Matrix.mul_assoc]
