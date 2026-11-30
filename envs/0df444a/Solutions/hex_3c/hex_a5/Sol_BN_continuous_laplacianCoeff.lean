-- Prove2me | solution 1 for BN.continuous_laplacianCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:55:15.471656+00:00
-- url     : https://prove2.me/submissions/51032442-6c9a-4451-9d03-dcb97c734cf1

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_f8.hex_f0.Thm_BN_laplacianCoeff_eq_min
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [Fintype n] [DecidableEq n]
namespace BN
theorem _root_.solution (i j : n) :
    Continuous fun X : Matrix n n ℝ => laplacianCoeff X i j := by
  simp_rw [laplacianCoeff_eq_min]
  by_cases hij : i < j
  · simp [hij]
    exact ((continuous_apply_apply i j).min continuous_const).pow 2
  · simp [hij]
    exact continuous_const
end BN
