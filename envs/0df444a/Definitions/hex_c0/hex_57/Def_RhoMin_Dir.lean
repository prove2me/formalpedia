-- Prove2me | Definitions.hex_c0.hex_57.Def_RhoMin_Dir
-- name    : RhoMin_Dir
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-11-27T22:06:38.706508+00:00
-- url     : https://prove2.me/theorems/c057198e-b05f-4308-9d6b-6ebad6c4f9e3
-- title:
--   Directed walks in a list, ends, and counting vertices in a set
-- statement:
--   Three notions about a finite sequence $l = (x_0, x_1, \dots, x_k)$ of vertices of a type $V$ and a relation $A$ on $V$, read as the arc relation of a digraph.
--
--   1. $l$ is a **walk** of $A$ if every consecutive pair is an arc: $A(x_{i-1}, x_i)$ for all $i$. The empty sequence and one-vertex sequences are walks.
--   2. A vertex $x$ is an **end** of $l$ if it is the first or the last element of $l$.
--   3. For a finite set $S$, the **count** of $l$ in $S$ is the number of entries of $l$ that lie in $S$.
--
--   A directed path, in the sense used for the upper bound, is a walk without repeated vertices; these notions are used to state how a path meets the pieces of a chain.
--
--   **Formalization Note** Sequences are lists; the empty list has no end.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 5, Section 3 (the convention after Lemma 3.2: a path is a directed path with distinct vertices)

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace RhoMin

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

def Walk (A : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => A x y ∧ Walk A (y :: l)

def IsEnd (x : V) (l : List V) : Prop := l.head? = some x ∨ l.getLast? = some x

def cnt (S : Finset V) (l : List V) : ℕ := l.countP (fun x => decide (x ∈ S))
end RhoMin


