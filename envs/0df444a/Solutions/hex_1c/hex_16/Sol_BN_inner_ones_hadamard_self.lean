-- Prove2me | solution 1 for BN.inner_ones_hadamard_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:47:07.596683+00:00
-- url     : https://prove2.me/submissions/fe65f24c-321c-41f6-937c-57876b30d6e8

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_15.hex_3d.Thm_BN_inner_eq_sum
import Theorems.hex_dd.hex_af.Thm_BN_inner_self
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [DecidableEq n] [LinearOrder n]
namespace BN
theorem _root_.solution (X : Matrix n n ℝ) :
    inner (ones : Matrix n n ℝ) (X ⊙ X) = inner X X := by
  rw [inner_eq_sum, inner_self]
  simp [ones, hadamard_apply, pow_two]
end BN
