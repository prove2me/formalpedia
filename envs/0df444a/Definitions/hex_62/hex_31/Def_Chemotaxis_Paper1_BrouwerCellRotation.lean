-- Prove2me | Definitions.hex_62.hex_31.Def_Chemotaxis_Paper1_BrouwerCellRotation
-- name    : Chemotaxis_Paper1_BrouwerCellRotation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:33.505306+00:00
-- url     : https://prove2.me/theorems/6231253a-99cb-588a-bb69-a6b253fa2b47
-- title:
--   Admissible Barycentric Mesh Cells and Cyclic Step Indices
-- statement:
--   For $n,k\in\mathbb N$, an integer base $p\in\mathbb Z^{n+1}$ and a permutation of the $n$ step indices specify an admissible mesh cell exactly when
--   $$
--   \sum_{i=0}^{n}p_i=k,\qquad p_i^{(t)}\geq 0\quad\text{for every }0\leq t\leq n\text{ and every }0\leq i\leq n,
--   $$
--   where $p^{(t)}$ is the vertex reached after the first $t$ unit transfers in the specified order. Admissibility is decidable. As a separate auxiliary fact, for every $s\in\{0,\ldots,n-1\}$ with $s+1<n$, the cyclic successor of $s$ has index $s+1$.
--
--   The admissibility condition selects the lattice chains whose bases have the prescribed mesh sum and whose vertices remain nonnegative. The successor identity specifies the index advance in the case without wraparound.
-- source:
--   Chemotaxis/Paper1/BrouwerCellRotation.lean, lines 71-117, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f7.hex_68.Def_Chemotaxis_Paper1_BrouwerNDim
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Set Finset Filter Topology
/-- A cell is *valid at mesh `k`* iff its base sums to `k` and every chain vertex is a
nonnegative lattice point. -/
def cellValid {n : ℕ} (k : ℕ) (p : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∑ i, p i = (k : ℤ)) ∧ ∀ t i, 0 ≤ chainVZ p σ t i
instance {n : ℕ} (k : ℕ) (p : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) :
    Decidable (cellValid k p σ) := by unfold cellValid; infer_instance
/-- `finRotate n` advances a step index without wrapping below `n`: for `s : Fin n` with
`s.val + 1 < n`, `(finRotate n s).val = s.val + 1`. -/
theorem finRotate_val_of_lt {n : ℕ} {s : Fin n} (hs : s.val + 1 < n) :
    (finRotate n s).val = s.val + 1 := by
  cases n with
  | zero => exact absurd s.isLt (by omega)
  | succ m =>
    rw [finRotate_apply]
    have : ((s + 1 : Fin (m + 1))).val = (s.val + 1) % (m + 1) := by
      rw [Fin.add_def]; simp
    rw [this, Nat.mod_eq_of_lt hs]
end Chemotaxis.Paper1
end


