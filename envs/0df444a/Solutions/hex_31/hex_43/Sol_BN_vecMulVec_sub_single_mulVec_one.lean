-- Prove2me | solution 1 for BN.vecMulVec_sub_single_mulVec_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:33.147166+00:00
-- url     : https://prove2.me/submissions/d4a3b2e7-7f5e-447e-bff3-410e4be9935f

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_db.hex_f2.Thm_BN_sub_single_dotProduct_one
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [LinearOrder n]
namespace BN
theorem _root_.solution (i j : n) :
    vecMulVec (e i - e j) (e i - e j) *ᵥ (1 : n → ℝ) = 0 := by
  rw [vecMulVec_mulVec, sub_single_dotProduct_one]
  simp
end BN
