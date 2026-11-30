-- Prove2me | solution 2 for BN.MX_z0_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:02:49.22793+00:00
-- url     : https://prove2.me/submissions/3f1f9278-7f28-4d15-b332-8d177616434b

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_ca.hex_1b.Thm_BN_idxZ0_ne_idxZ
import Theorems.hex_ab.hex_83.Thm_BN_Xconfig_isSymm
import Theorems.hex_bb.hex_70.Thm_BN_Xconfig_z0_z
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
theorem _root_.solution (i : Fin k) :
    M (Xconfig s t ρ x) idxZ0 (idxZ i) = 0 := by
  rw [M_apply_of_ne _ (Xconfig_isSymm s t ρ x) (idxZ0_ne_idxZ (p := p) i)]
  rw [posPart_apply, Xconfig_z0_z, max_eq_right (neg_nonpos.mpr (Real.sqrt_nonneg _)),
    zero_pow (by decide)]
end BN
