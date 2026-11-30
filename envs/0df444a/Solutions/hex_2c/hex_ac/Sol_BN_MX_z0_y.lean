-- Prove2me | solution 1 for BN.MX_z0_y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:50:33.033233+00:00
-- url     : https://prove2.me/submissions/bb1aaa48-b0cf-41ca-b988-5fcf0b5b08ba

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_75.hex_39.Thm_BN_idxZ0_ne_idxY
import Theorems.hex_ab.hex_83.Thm_BN_Xconfig_isSymm
import Theorems.hex_ac.hex_8a.Thm_BN_Xconfig_z0_y
import Theorems.hex_5b.hex_7c.Thm_BN_M_apply_of_ne
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) (j : Fin p) :
    M (Xconfig s t ρ x) idxZ0 (idxY j) = ρ j * x j ^ 2 := by
  rw [M_apply_of_ne _ (Xconfig_isSymm s t ρ x) (idxZ0_ne_idxY (k := k) j)]
  rw [posPart_apply, Xconfig_z0_y]
  have hnn : 0 ≤ Real.sqrt (ρ j) * x j :=
    mul_nonneg (Real.sqrt_nonneg _) (hx j)
  rw [max_eq_left hnn, mul_pow, Real.sq_sqrt (hρ j).le]
end BN
