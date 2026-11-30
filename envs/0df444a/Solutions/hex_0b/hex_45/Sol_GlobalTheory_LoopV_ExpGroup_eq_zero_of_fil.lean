-- Prove2me | solution 1 for GlobalTheory.LoopV.ExpGroup.eq_zero_of_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:10:06.701416+00:00
-- url     : https://prove2.me/submissions/533e04b0-81d4-4c72-ac21-e309ff466007

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_e0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.ExpGroup
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.ExpGroup
theorem _root_.solution {n : ℕ} (h : N ≤ n) {x : Matrix (Fin N) (Fin N) K} (hx : x ∈ fil K N n) :
    x = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  exact hx i j (by have := j.isLt; omega)
end GlobalTheory.LoopV.ExpGroup
