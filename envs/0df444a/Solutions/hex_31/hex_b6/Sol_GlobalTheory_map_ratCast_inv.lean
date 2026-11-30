-- Prove2me | solution 1 for GlobalTheory.map_ratCast_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:04.714348+00:00
-- url     : https://prove2.me/submissions/a762b281-2b09-45d5-9703-c2c592569e56

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]
namespace GlobalTheory
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℚ) :
    (B⁻¹).map (Rat.castHom ℝ) = (B.map (Rat.castHom ℝ))⁻¹ := by
  have h1 := (Rat.castHom ℝ).map_det B
  have h2 := (Rat.castHom ℝ).map_adjugate B
  rw [RingHom.mapMatrix_apply] at h1 h2
  rw [RingHom.mapMatrix_apply] at h2
  rw [Matrix.inv_def, Matrix.inv_def, ← h1, ← h2]
  ext i j
  simp [Ring.inverse_eq_inv']
end GlobalTheory
