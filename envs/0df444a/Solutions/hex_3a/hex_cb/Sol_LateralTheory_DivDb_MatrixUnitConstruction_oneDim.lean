-- Prove2me | solution 1 for LateralTheory.DivDb.MatrixUnitConstruction.oneDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:56:52.661084+00:00
-- url     : https://prove2.me/submissions/c837f982-d8d7-4002-9429-45a755deb85e

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
import Theorems.hex_36.hex_e4.Thm_LateralTheory_DivDb_MatrixUnitConstruction_idem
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
theorem _root_.solution (hp : Sys p) (hc : Corner A p) {i j : Fin n} {x y : Mat C N} (h : Pr A p i j x y)
    {a : Mat C N} (ha : a ∈ A) : ∃ c : C, p i * a * p j = c • x := by
  obtain ⟨c, hc1⟩ := hc.2 (a * p j * y) (A.mul_mem (A.mul_mem ha (hc.1 j)) h.2.1) i
  refine ⟨c, ?_⟩
  have hy : y * p i = y := sand_right hp h.2.2.2.1
  have h1 : p i * a * p j * y = c • p i := by
    calc p i * a * p j * y = p i * a * p j * (y * p i) := by rw [hy]
      _ = p i * (a * p j * y) * p i := by simp only [mul_assoc]
      _ = c • p i := hc1
  calc p i * a * p j = p i * a * p j * p j := by rw [mul_assoc (p i * a) (p j) (p j), idem hp j]
    _ = p i * a * p j * (y * x) := by rw [h.2.2.2.2.2]
    _ = (p i * a * p j * y) * x := by simp only [mul_assoc]
    _ = c • x := by rw [h1, smul_mul_assoc, sand_left hp h.2.2.1]
end LateralTheory.DivDb.MatrixUnitConstruction
