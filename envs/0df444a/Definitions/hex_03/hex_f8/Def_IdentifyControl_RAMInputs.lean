-- Prove2me | Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs
-- name    : IdentifyControl_RAMInputs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:11.744395+00:00
-- url     : https://prove2.me/theorems/03f8afff-b56a-5f4b-a588-78691c5ecca9
-- title:
--   Real-RAM input layouts, value oracle and independence oracle
-- statement:
--   How instances with real data are handed to a real-RAM program: for Corollary 3.3, index cells $m,k$ and real cells $w$, then $x_0,\dots,x_k$; for Corollary 4.2, index cells $n,m,s,t$, the tails and the heads of the arcs, and real cells $w$; for Corollaries 5.2 and 5.4, index cell $m$ and real cells $w$; for Theorem 6.1, index cells $m$, the list length and the bits of the listed vectors, and real cells $w$. A **value oracle** for $f$ answers a query with $f$ of the queried set; an **independence oracle** for $M$ answers $1$ if the queried set is independent and $0$ otherwise.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Corollaries 3.3, 4.2, 5.2, 5.4 and Theorem 6.1, pp. 8–17 (PDF 9–18)

import Mathlib
import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding

set_option autoImplicit false

namespace IdentifyControl

/-!
# Input layouts and oracles for the real-RAM statements

How an instance with real data is handed to a program of `Def_IdentifyControl_RealRAM`: discrete
data in the index cells `N[0], N[1], …`, real data in the real cells `R[0], R[1], …`. The output
is an arc set read from the index cells (`outputSet`). Ground sets are `Fin m`.
-/

/-- A real vector `v ∈ ℝ^m` as a list, in coordinate order. -/
def vecList {m : ℕ} (v : Fin m → ℝ) : List ℝ := List.ofFn v

/-- Corollary 3.3: index cells `m, k`; real cells `w₀, …, w_{m−1}`, then the coordinates of
`x₀, x₁, …, x_k` one point after the other. -/
def basisInput {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ) : List ℕ × List ℝ :=
  ([m, k], vecList w ++ (List.ofFn fun i => vecList (xs i)).flatten)

/-- Corollary 4.2: index cells `n, m, s, t`, the tails of arcs `0, …, m−1`, then their heads;
real cells: the weights `w₀, …, w_{m−1}`. -/
def graphInput (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ) :
    List ℕ × List ℝ :=
  ([G.n, G.arcs.length, s.val, t.val] ++ G.arcs.map (fun p => p.1.val) ++
      G.arcs.map (fun p => p.2.val),
    vecList w)

/-- Corollaries 5.2 and 5.4: index cell `m`; real cells: the weights. The set function or matroid is
available only through the oracle. -/
def weightInput {m : ℕ} (w : Fin m → ℝ) : List ℕ × List ℝ :=
  ([m], vecList w)

/-- Theorem 6.1: index cells `m`, the length `L` of the list, then the `L · m` bits (`0`/`1`) of
the listed vectors, one vector after the other; real cells: the weights. -/
def explicitInput (I : ExplicitInst) (w : Fin I.m → ℝ) : List ℕ × List ℝ :=
  ([I.m, I.X.length] ++ I.X.flatMap (fun x => List.ofFn fun e => if x e then 1 else 0),
    vecList w)

/-- The oracle of a program that receives no oracle (every query answered `0`). -/
def noOracle : Oracle := fun _ => 0

/-- A **value oracle** for `f : 2^{Fin m} → ℝ`: the query `(i₁, …, i_r)` is answered with
`f({e : e = i_j for some j})` (indices `≥ m` are ignored). -/
noncomputable def valueOracle {m : ℕ} (f : Finset (Fin m) → ℝ) : Oracle :=
  fun l => open Classical in f (Finset.univ.filter fun e : Fin m => e.val ∈ l)

/-- An **independence oracle** for a matroid `M` on `Fin m`: the query `(i₁, …, i_r)` is answered
`1` if `{e : e = i_j for some j}` is independent and `0` otherwise. -/
noncomputable def indepOracle {m : ℕ} (M : Matroid (Fin m)) : Oracle :=
  fun l => open Classical in if M.Indep {e : Fin m | e.val ∈ l} then 1 else 0

end IdentifyControl


