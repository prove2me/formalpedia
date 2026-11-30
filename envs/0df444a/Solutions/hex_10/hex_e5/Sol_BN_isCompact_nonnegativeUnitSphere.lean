-- Prove2me | solution 1 for BN.isCompact_nonnegativeUnitSphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:55:52.373777+00:00
-- url     : https://prove2.me/submissions/0fade4a6-0dfb-4aa5-984f-b7b3df0bfe56

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Theorems.hex_66.hex_d8.Thm_BN_isClosed_nonnegativeUnitSphere

set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution : IsCompact (nonnegativeUnitSphere (n := n)) := by
  have hsub : nonnegativeUnitSphere ⊆ (univ.pi fun _ : n ↦ Icc (0 : ℝ) 1) := by
    intro p ⟨hp, hsq⟩ i _
    have hi : p i ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun j _ ↦ sq_nonneg (p j)) (Finset.mem_univ i)
      exact this.trans_eq hsq
    exact ⟨hp i, (sq_le_one_iff₀ (hp i)).1 hi⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    isClosed_nonnegativeUnitSphere hsub
end BN
