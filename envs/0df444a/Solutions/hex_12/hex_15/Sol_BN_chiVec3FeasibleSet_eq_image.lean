-- Prove2me | solution 1 for BN.chiVec3FeasibleSet_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:15:20.250161+00:00
-- url     : https://prove2.me/submissions/07469ed5-b8db-4594-9c02-4d058bfbe4c0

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
import Theorems.hex_b1.hex_6c.Thm_BN_ChiVec3Feasible_mem_image_param
import Theorems.hex_a9.hex_e5.Thm_BN_ChiVec3Feasible_of_mem_image_param

set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution :
    {X : Matrix V V ℝ | ChiVec3Feasible G X} =
      (fun p : (V → ℝ) × (V → ℝ) => vecMulVec p.1 p.1 + vecMulVec p.2 p.2) ''
        chiVec3Param G := by
  ext X
  exact ⟨ChiVec3Feasible.mem_image_param, ChiVec3Feasible.of_mem_image_param⟩
end BN
