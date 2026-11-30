-- Prove2me | solution 1 for BN.posSemidef_add_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:53:33.006136+00:00
-- url     : https://prove2.me/submissions/9f583d42-075d-4bc1-8b6e-12979b18bb05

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
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add


set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution (u v : V → ℝ) :
    (vecMulVec u u + vecMulVec v v).PosSemidef :=
  ((posSemidef_vecMulVec_self_star (R := ℝ) u).add
    (posSemidef_vecMulVec_self_star (R := ℝ) v))
end BN
