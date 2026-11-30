-- Prove2me | solution 1 for BN.continuous_adjMatrix_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:20.511244+00:00
-- url     : https://prove2.me/submissions/d2e29c6c-2a33-485c-afac-223678088d8e

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V]
namespace BN
theorem _root_.solution :
    Continuous fun y : V → ℝ => y ⬝ᵥ G.adjMatrix ℝ *ᵥ y :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
end BN
