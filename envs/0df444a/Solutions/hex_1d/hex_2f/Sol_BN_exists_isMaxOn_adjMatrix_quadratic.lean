-- Prove2me | solution 1 for BN.exists_isMaxOn_adjMatrix_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:39:19.05892+00:00
-- url     : https://prove2.me/submissions/42060937-b250-48ba-b2e0-17862e789210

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
import Theorems.hex_1c.hex_2f.Thm_BN_continuous_adjMatrix_quadratic
import Theorems.hex_f5.hex_e9.Thm_BN_stdSimplex_nonempty

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution [Nonempty V] :
    ∃ y, y ∈ stdSimplex ℝ V ∧
      IsMaxOn (fun y : V → ℝ => y ⬝ᵥ G.adjMatrix ℝ *ᵥ y) (stdSimplex ℝ V) y :=
  (isCompact_stdSimplex ℝ V).exists_isMaxOn stdSimplex_nonempty
    continuous_adjMatrix_quadratic.continuousOn
end BN
