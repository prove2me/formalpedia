-- Prove2me | Definitions.hex_20.hex_a2.Def_QuasiKernelOverlap
-- name    : QuasiKernelOverlap
-- status  : Definition
-- author  : @username
-- created : 2026-12-17T13:10:04.35979+00:00
-- url     : https://prove2.me/theorems/20a2130f-4628-517c-9abf-d5f8bc541b81
-- title:
--   Eligible common successors of two vertices in a quasi-kernel
-- statement:
--   Let $D$ be a finite loopless digraph. Opposite arcs are allowed. Write $N_D^+[Q]$ for the union of $Q$ and its out-neighbors. A quasi-kernel is an independent set $Q$ from which every vertex is reachable in at most two directed steps. Let $E(D)$ be the union of all quasi-kernels of $D$. Its vertices are called eligible.
--
--   For a nonnegative integer $L$, the bounded overlap condition is
--   $$
--   |N_D^+(u)\cap N_D^+(v)\cap E(D)|\le L
--   $$
--   whenever $u$ and $v$ are distinct members of a single quasi-kernel. Here $N_D^+(u)$ is the open out-neighborhood. Each common successor can witness eligibility in a different quasi-kernel.
--
--   This parameter records how often two vertices that can be selected together reach the same eligible vertex directly. A source-free digraph has positive indegree at every vertex.
--
--   **Formalization Note** The outward reachability and eligibility conventions agree with the original mission. This file provides the finite graph definitions on Lean 4.33.1.
-- source:
--   Adaptive deletion and common successors inside a quasi-kernel (17 December 2026), pp. 1 and 4, §§1 and 4, definition of Λ₂. Mission https://prove2.me/missions/On_the_small_quasi-kernel_conjecture_and_the_large_quasi-kernel_conjecture

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

set_option autoImplicit false

/- The outward convention of the quasi-kernel mission.
   Only the finite graph interface is needed here. -/

namespace BorelGraphMission

universe u

structure Digraph (X : Type u) where
  Arc : X → X → Prop
  loopless : ∀ x : X, ¬ Arc x x

namespace Digraph

variable {X : Type u} (D : Digraph X)

def induce (S : Set X) : Digraph S where
  Arc x y := D.Arc x.val y.val
  loopless x := D.loopless x.val

def IsIndependent (S : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ S → y ∈ S → ¬ D.Arc x y

end Digraph
end BorelGraphMission

namespace QuasiKernelBounds

open BorelGraphMission

universe u

/-- Direct coverage includes the chosen vertices. -/
noncomputable def closedOut {V : Type u} [Fintype V] (D : Digraph V)
    (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun y => y ∈ S ∨ ∃ x ∈ S, D.Arc x y

def OutwardQuasiKernel {V : Type u} [Fintype V] (D : Digraph V) (Q : Finset V) : Prop :=
  D.IsIndependent (Q : Set V) ∧ ∀ y : V, y ∈ closedOut D (closedOut D Q)

def SourceFree {V : Type u} (D : Digraph V) : Prop :=
  ∀ y : V, ∃ x : V, D.Arc x y

def Eligible {V : Type u} [Fintype V] (D : Digraph V) (x : V) : Prop :=
  ∃ Q : Finset V, OutwardQuasiKernel D Q ∧ x ∈ Q

/-- Count a common successor if it belongs to some quasi-kernel of D.
    That quasi-kernel can be different from the one containing x and y. -/
noncomputable def commonEligible {V : Type u} [Fintype V] (D : Digraph V)
    (x y : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z => D.Arc x z ∧ D.Arc y z ∧ Eligible D z

/-- The bound is required only for pairs occurring together in a quasi-kernel. -/
def OverlapAtMost {V : Type u} [Fintype V] (D : Digraph V) (L : ℕ) : Prop :=
  ∀ Q : Finset V, OutwardQuasiKernel D Q →
    ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (commonEligible D x y).card ≤ L

end QuasiKernelBounds


