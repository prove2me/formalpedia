-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_sup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:29.046418+00:00
-- url     : https://prove2.me/submissions/00645593-0ffe-422a-955d-c6fb73298d1b

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_2a.hex_7d.Thm_Nikodym_LowerBound_X_sub_C_mem_pointIdeal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x y : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (hxy : x ≠ y) : pointIdeal x ⊔ pointIdeal y = ⊤ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have hne : y i - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : MvPolynomial (Fin d) K) =
      C (y i - x i)⁻¹ * ((X i - C (x i)) - (X i - C (y i))) := by
    rw [sub_sub_sub_cancel_left, ← C_sub, ← C_mul, inv_mul_cancel₀ hne, C_1]
  rw [h1]
  exact Ideal.mul_mem_left _ _ (Submodule.sub_mem _
    (Ideal.mem_sup_left (X_sub_C_mem_pointIdeal x i))
    (Ideal.mem_sup_right (X_sub_C_mem_pointIdeal y i)))
end Nikodym.LowerBound
