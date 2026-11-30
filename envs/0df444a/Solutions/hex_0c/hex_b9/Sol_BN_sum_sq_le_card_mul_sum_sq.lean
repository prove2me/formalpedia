-- Prove2me | solution 1 for BN.sum_sq_le_card_mul_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:15:44.626325+00:00
-- url     : https://prove2.me/submissions/6ec67abe-a3e1-43f4-8821-99228fb38ed6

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
import Theorems.hex_6f.hex_0e.Thm_BN_sum_sq_le_card_mul_sum_sq_finset

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BN
theorem _root_.solution {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    (∑ i, y i) ^ 2 ≤ Fintype.card ι * ∑ i, y i ^ 2 :=
  sum_sq_le_card_mul_sum_sq_finset Finset.univ y
end BN
