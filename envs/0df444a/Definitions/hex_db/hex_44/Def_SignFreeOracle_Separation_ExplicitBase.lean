-- Prove2me | Definitions.hex_db.hex_44.Def_SignFreeOracle_Separation_ExplicitBase
-- name    : SignFreeOracle_Separation_ExplicitBase
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:12:59.088706+00:00
-- url     : https://prove2.me/theorems/db447369-eddb-451a-821c-d57899578321
-- title:
--   Explicit base graphs by exhaustive search
-- statement:
--   This module defines an explicit base graph for the YES/NO graph families of Definition 3.6 by **exhaustive search**. It is the construction behind Lemma 3.5 ("there is an explicit family of connected $n$-regular graphs of huge girth").
--
--   For $n\in\mathbb N$ put $L_0(n)=\lfloor\log_2 n\rfloor+1$ and
--
--   $$
--   N(n)=2^{\,n^3L_0(n)^2},\qquad g(n)=100\,n^2\big(\lfloor\sqrt n\rfloor+1\big)L_0(n).
--   $$
--
--   1. **Tables.** A bit list $t$ of length $N^2$ describes a simple graph on $\{0,\dots,N-1\}$. Distinct $u$ and $v$ are adjacent when entry $uN+v$ or entry $vN+u$ of $t$ is set. The number $c$ describes the table $\mathrm{tableOf}(L,c)$, the list of its first $L$ binary digits.
--   2. **Test.** The Boolean test $\mathrm{checkB}(n,N,g,t)$ is the conjunction of three checks:
--      - every vertex has exactly $n$ neighbours;
--      - every vertex is reached from $0$ within $N$ rounds of breadth-first search;
--      - for every edge $\{u,w\}$, the vertex $w$ is not reached from $u$ within $g-2$ rounds once that edge is deleted, so no cycle of length less than $g$ passes through it.
--   3. **Search.** Starting from $(0,\mathrm{false})$, the search step examines the current candidate number $c$. If its table passes the test, it marks the state as found and stays there. Otherwise it moves on to $c+1$. The search runs for $2^{N^2}$ steps.
--   4. **Result.** $\mathrm{baseGraph}(n)$ is the graph of the table found, on $N(n)$ vertices. $\mathrm{baseOutput}(n)=1^{N}0$ followed by its $N^2$ adjacency bits, row by row.
--
--   All ingredients are finite computations, so the family is explicit in the sense of Lemma 3.5: a single terminating procedure prints each graph.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs, Sec. 3.2, Lemma 3.5 (explicit base graphs; existence by Erdos-Sachs) and Definition 3.6

import Mathlib

set_option autoImplicit false

namespace SignFreeOracle.Separation.ExplicitBase

/-- `⌊log₂ n⌋ + 1`, an integer upper bound for `log₂ n`. -/
def L0 (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- The exponent `n³ L0(n)²` of the vertex count. -/
def expo (n : ℕ) : ℕ := n ^ 3 * L0 n ^ 2

/-- The vertex count `2^(n³ L0(n)²)` of the explicit base graph. -/
def baseN (n : ℕ) : ℕ := 2 ^ expo n

/-- The integer girth target `100 n² (⌊√n⌋+1) L0(n)`. -/
def girthBound (n : ℕ) : ℕ := 100 * n ^ 2 * (Nat.sqrt n + 1) * L0 n

/-- Adjacency read from a table `t` of `N²` bits (entry `u*N+v`), symmetrized, loops removed. -/
def adjB (N : ℕ) (t : List Bool) (u v : ℕ) : Bool :=
  (u != v) && (t.getD (u * N + v) false || t.getD (v * N + u) false)

/-- The degree of `u` among the vertices `0, …, N-1`. -/
def degB (N : ℕ) (t : List Bool) (u : ℕ) : ℕ :=
  ((List.range N).filter (fun v => adjB N t u v)).length

/-- All vertices have degree `n`. -/
def regularB (n N : ℕ) (t : List Bool) : Bool :=
  (List.range N).all (fun u => degB N t u == n)

/-- Adjacency with the edge `{a, b}` removed. -/
def adjE (N : ℕ) (t : List Bool) (a b x y : ℕ) : Bool :=
  adjB N t x y && !((x == a && y == b) || (x == b && y == a))

/-- One breadth-first-search round in the graph with the edge `{a, b}` removed. -/
def reachStep (N : ℕ) (t : List Bool) (a b : ℕ) (R : List Bool) : List Bool :=
  (List.range N).map (fun y =>
    R.getD y false || (List.range N).any (fun x => R.getD x false && adjE N t a b x y))

/-- The vertices reachable from `u` by walks of length at most `k` avoiding the edge `{a, b}`,
as a list of `N` bits. -/
def reachSet (N : ℕ) (t : List Bool) (a b u k : ℕ) : List Bool :=
  (reachStep N t a b)^[k] ((List.range N).map (fun y => y == u))

/-- Every vertex is reachable from `0` within `N` rounds. -/
def connectedB (N : ℕ) (t : List Bool) : Bool :=
  (List.range N).all (fun v => (reachSet N t N N 0 N).getD v false)

/-- No edge `{u, w}` closes a cycle of length less than `g`: `w` is not reachable from `u` within
`g - 2` rounds once the edge is removed. -/
def girthB (N g : ℕ) (t : List Bool) : Bool :=
  (List.range N).all (fun u => (List.range N).all (fun w =>
    !adjB N t u w || !(reachSet N t u w u (g - 2)).getD w false))

/-- The decidable test applied to each candidate table. -/
def checkB (n N g : ℕ) (t : List Bool) : Bool :=
  regularB n N t && connectedB N t && girthB N g t

/-- The table encoded by the number `c`: its first `L` binary digits. -/
def tableOf (L c : ℕ) : List Bool := (List.range L).map (fun i => c.testBit i)

/-- One step of the exhaustive search over candidate numbers `c`. -/
def searchStep (n N g : ℕ) (s : ℕ × Bool) : ℕ × Bool :=
  if s.2 then s
  else if checkB n N g (tableOf (N * N) s.1) then (s.1, true) else (s.1 + 1, false)

/-- The candidate number found after `2^(N²)` search steps. -/
def searchResult (n : ℕ) : ℕ :=
  ((searchStep n (baseN n) (girthBound n))^[2 ^ (baseN n * baseN n)] (0, false)).1

/-- The adjacency table of the explicit base graph. -/
def baseTable (n : ℕ) : List Bool := tableOf (baseN n * baseN n) (searchResult n)

/-- The explicit base graph. -/
def baseGraph (n : ℕ) : SimpleGraph (Fin (baseN n)) where
  Adj u v := adjB (baseN n) (baseTable n) u v = true
  symm := ⟨by
    intro u v h
    simp only [adjB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at h ⊢
    exact ⟨fun e => h.1 e.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro v h
    simp [adjB] at h⟩

/-- The printed description: `1^N 0` followed by the `N²` adjacency bits, row by row. -/
def baseOutput (n : ℕ) : List Bool :=
  List.replicate (baseN n) true ++ [false] ++
    (List.range (baseN n)).flatMap (fun u =>
      (List.range (baseN n)).map (fun v => adjB (baseN n) (baseTable n) u v))

end SignFreeOracle.Separation.ExplicitBase


