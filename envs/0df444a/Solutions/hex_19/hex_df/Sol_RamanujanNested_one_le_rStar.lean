-- Prove2me | solution 1 for RamanujanNested.one_le_rStar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:54:07.091272+00:00
-- url     : https://prove2.me/submissions/633adbc9-a1cb-41ed-8d39-7f83a0d8ae46

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {A : ℝ} (hA : 0 ≤ A) : 1 ≤ rStar A := by
  unfold rStar
  have h1 : (4 : ℝ) ≤ A ^ 2 + 4 := by nlinarith [sq_nonneg A]
  have h2 : Real.sqrt 4 ≤ Real.sqrt (A ^ 2 + 4) := Real.sqrt_le_sqrt h1
  have h3 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  linarith [h2, h3]
end RamanujanNested
