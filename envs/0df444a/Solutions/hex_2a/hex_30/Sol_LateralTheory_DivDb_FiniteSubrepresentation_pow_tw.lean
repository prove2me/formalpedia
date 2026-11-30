-- Prove2me | solution 1 for LateralTheory.DivDb.FiniteSubrepresentation.pow_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:32.753696+00:00
-- url     : https://prove2.me/submissions/04696c7a-6935-4b8c-b920-c99b83049b57

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_64.Def_Development_EtaleCohomology_DivisorCycles_FinSubOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FiniteSubrepresentation
variable {K : Type} [Field K] {N n : ℕ}
namespace LateralTheory.DivDb.FiniteSubrepresentation
theorem _root_.solution (X : Matrix (Fin N) (Fin N) K) (Y : Matrix (Fin n) (Fin n) K) (T : Matrix (Fin N) (Fin n) K)
    (h : X * T = T * Y) (k : ℕ) : X ^ k * T = T * Y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
end LateralTheory.DivDb.FiniteSubrepresentation
