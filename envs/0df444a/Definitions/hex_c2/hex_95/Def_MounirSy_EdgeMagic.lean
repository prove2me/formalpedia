-- Prove2me | Definitions.hex_c2.hex_95.Def_MounirSy_EdgeMagic
-- name    : MounirSy_EdgeMagic
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:06:43.509035+00:00
-- url     : https://prove2.me/theorems/c295daaa-b6aa-5214-b1a0-5d3befa92b3b
-- title:
--   Attainable edge counts of edge-magic simple graphs
-- statement:
--   An edge count $m$ is attainable on $n$ vertices if there is a simple graph on $n$ vertices with $m$ edges and a bijective labelling of the vertices and edges by the integers from $1$ to $n+m$. For every edge, its label plus the labels of its two endpoints must equal a single common integer.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/010-pikhurko/Pikhurko.lean#L2835-L2842

-- Mounir Sy directed this work with OpenAI Codex.
-- Source: https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/010-pikhurko/Pikhurko.lean
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Sym.Sym2.Order

namespace Pikhurko

/-- Standard-library formulation with the actual unordered edge set. The
labelling is an equivalence onto the closed interval of integer labels.
For an unordered edge, inf and sup are its two endpoints in increasing order. -/
def Attainable (n m : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m ∧
    ∃ (L : (Fin n ⊕ ↥G.edgeSet) ≃ ↥(Set.Icc (1:ℤ) ((n:ℤ)+m))) (s : ℤ),
    ∀ e : G.edgeSet, (L (.inl e.val.inf)).val + (L (.inl e.val.sup)).val +
      (L (.inr e)).val = s

end Pikhurko


