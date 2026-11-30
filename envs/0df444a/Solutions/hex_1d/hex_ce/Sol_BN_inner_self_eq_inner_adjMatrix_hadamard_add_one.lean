-- Prove2me | solution 1 for BN.inner_self_eq_inner_adjMatrix_hadamard_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:09:45.702411+00:00
-- url     : https://prove2.me/submissions/92421b22-dc73-4753-bb1e-9c87ad4b9285

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
import Theorems.hex_a0.hex_c1.Thm_BN_inner_onesMatrix_hadamard_self
import Theorems.hex_89.hex_ea.Thm_BN_onesMatrix_eq_adjMatrix_add_offEdgeMatrix
import Theorems.hex_8d.hex_6c.Thm_BN_inner_add_left


set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {X : Matrix V V ℝ}
    (hX : ChiVec3Feasible G X) :
    inner X X = inner (G.adjMatrix ℝ) (X ⊙ X) + 1 := by
  rw [← inner_onesMatrix_hadamard_self, onesMatrix_eq_adjMatrix_add_offEdgeMatrix (G := G),
    inner_add_left, hX.2.2.1]
end BN
