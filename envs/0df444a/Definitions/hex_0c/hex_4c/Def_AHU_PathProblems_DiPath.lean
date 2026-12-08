-- Prove2me | Definitions.hex_0c.hex_4c.Def_AHU_PathProblems_DiPath
-- name    : AHU_PathProblems_DiPath
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:37.695487+00:00
-- url     : https://prove2.me/theorems/0c4ccc6b-4f05-5245-9209-c0e3d31e8050
-- title:
--   Paths in a directed graph
-- statement:
--   A directed graph $G=(V,E)$ is given by its edge relation $E$. A **path** from $v$ to $w$ is a sequence of edges $(v,u_1),(u_1,u_2),\dots,(u_{k-1},w)$ of $E$, with $k\ge0$. Vertices may repeat. It is encoded by the list $[u_1,\dots,u_k]$ of the vertices after $v$, so $u_k=w$. The path of zero length from $v$ to $v$ is the empty list. `DiPath E v w` is the type of these paths, which is countable when $V$ is.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §5.6, p. 197 and §5.10, p. 207 (paths and their labels)

import Mathlib

namespace AHU.PathProblems

/-!
# Paths in a directed graph (AHU 1974, §§5.6, 5.10)

A directed graph `G = (V, E)` is given by its edge relation `E : V → V → Prop`. A path from `v`
to `w` is a sequence of edges `(v, u₁), (u₁, u₂), …, (u_{k−1}, w)` of `E`, `k ≥ 0`; it is encoded
by the list `[u₁, …, u_k]` of the vertices after `v` (so `u_k = w`), and the path of zero length
from `v` to `v` is the empty list. Vertices may repeat (paths may run around cycles, p. 197).
-/

/-- `IsPathFrom E v w p`: the list `p = [u₁, …, u_k]` is a path `v, u₁, …, u_k = w` of `E`
(the empty list: the path of zero length, which requires `v = w`). -/
def IsPathFrom {V : Type*} (E : V → V → Prop) : V → V → List V → Prop
  | v, w, [] => v = w
  | v, w, u :: rest => E v u ∧ IsPathFrom E u w rest

/-- The paths of `E` from `v` to `w`. -/
def DiPath {V : Type*} (E : V → V → Prop) (v w : V) : Type _ :=
  {p : List V // IsPathFrom E v w p}

instance {V : Type*} [Countable V] (E : V → V → Prop) (v w : V) : Countable (DiPath E v w) :=
  inferInstanceAs (Countable {p : List V // IsPathFrom E v w p})

example : IsPathFrom (fun i j : Fin 3 => j = i + 1) 0 2 [1, 2] := ⟨rfl, rfl, rfl⟩

end AHU.PathProblems


