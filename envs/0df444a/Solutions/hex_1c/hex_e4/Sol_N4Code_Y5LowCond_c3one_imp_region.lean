-- Prove2me | solution 1 for N4Code.Y5LowCond_c3one_imp_region
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:20.935763+00:00
-- url     : https://prove2.me/submissions/e0a4d95e-b661-4200-b523-f7b957cd8b11

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ)
    (hw1le : w1 ≤ count C 1) (hw6le : w6 ≤ count C 6)
    (hcond : Y5LowCondC3one C w1 w5 w6) :
    count C 6 + 3 ≤ 2 * w6 ∧
      2 * (count C 1 - w1 + 1) + 2 * w6 + 2 ≤ count C 1 + count C 6 := by
  rcases hcond with ⟨heq, hw6ge, hw5le⟩
  have hw5le' : w5 ≤ count C 5 := by omega
  have hZ1 : (w1 : ℤ) + (w5 : ℤ) + ((count C 6 : ℤ) - w6) =
      ((count C 1 : ℤ) - w1) + ((count C 5 : ℤ) - w5) + (w6 : ℤ) + 1 := by
    exact_mod_cast heq
  have hZ2 : 2 * (w6 : ℤ) ≤ 2 * (w1 : ℤ) + (count C 6 : ℤ) - count C 1 - 4 := by
    have hw5leZ : 2 * (w5 : ℤ) + 3 ≤ (count C 5 : ℤ) := by exact_mod_cast hw5le
    omega
  have hc1w1 : (((count C 1 - w1 + 1) : ℕ) : ℤ) = (count C 1 : ℤ) - (w1 : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hw1le]
    norm_num
  have hZ3 : (2 : ℤ) * (((count C 1 - w1 + 1) : ℕ) : ℤ) + 2 * (w6 : ℤ) + 2 ≤
      (count C 1 : ℤ) + (count C 6 : ℤ) := by
    rw [hc1w1]
    omega
  exact ⟨hw6ge, by exact_mod_cast hZ3⟩
end N4Code
