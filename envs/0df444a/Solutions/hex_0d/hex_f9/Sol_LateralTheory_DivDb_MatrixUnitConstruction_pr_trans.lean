-- Prove2me | solution 1 for LateralTheory.DivDb.MatrixUnitConstruction.pr_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:56:46.780538+00:00
-- url     : https://prove2.me/submissions/4ea00197-869c-4fa4-a58c-5c4027609a77

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
import Theorems.hex_58.hex_02.Thm_LateralTheory_DivDb_MatrixUnitConstruction_sand_left
import Theorems.hex_91.hex_34.Thm_LateralTheory_DivDb_MatrixUnitConstruction_sand_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.MatrixUnitConstruction
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {A : Subalgebra C (Mat C N)} {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.MatrixUnitConstruction
theorem _root_.solution (hp : Sys p) {i j k : Fin n} {x y x' y' : Mat C N} (h : Pr A p i j x y)
    (h' : Pr A p j k x' y') : Pr A p i k (x * x') (y' * y) := by
  refine ⟨A.mul_mem h.1 h'.1, A.mul_mem h'.2.1 h.2.1, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, sand_left hp h.2.2.1, mul_assoc, sand_right hp h'.2.2.1]
  · rw [← mul_assoc, sand_left hp h'.2.2.2.1, mul_assoc, sand_right hp h.2.2.2.1]
  · rw [show x * x' * (y' * y) = x * (x' * y') * y by simp only [mul_assoc], h'.2.2.2.2.1,
      sand_right hp h.2.2.1, h.2.2.2.2.1]
  · rw [show y' * y * (x * x') = y' * (y * x) * x' by simp only [mul_assoc], h.2.2.2.2.2,
      sand_right hp h'.2.2.2.1, h'.2.2.2.2.2]
end LateralTheory.DivDb.MatrixUnitConstruction
