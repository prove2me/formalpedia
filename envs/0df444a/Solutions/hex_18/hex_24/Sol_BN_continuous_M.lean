-- Prove2me | solution 1 for BN.continuous_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:03:08.836947+00:00
-- url     : https://prove2.me/submissions/9de5412f-e368-471a-a66a-75763308063b

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_3c.hex_a5.Thm_BN_continuous_laplacianCoeff
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_2a.hex_10.Thm_BN_IsCompletelyPositive_smul


set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
namespace BN
theorem _root_.solution : Continuous (fun X : Matrix n n ℝ => M X) := by
  unfold M
  refine Continuous.add ?hadamard ?sum
  · refine continuous_matrix fun i j ↦
      (continuous_apply_apply i j).mul (continuous_apply_apply i j)
  · refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_laplacianCoeff i j).smul continuous_const
end BN
