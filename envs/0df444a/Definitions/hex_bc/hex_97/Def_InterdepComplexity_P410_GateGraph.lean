-- Prove2me | Definitions.hex_bc.hex_97.Def_InterdepComplexity_P410_GateGraph
-- name    : InterdepComplexity_P410_GateGraph
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T03:05:58.248226+00:00
-- url     : https://prove2.me/theorems/bc976fe3-d45c-51f1-b4c6-3c6fc48f2608
-- title:
--   Gate graph $DG(v)$ for two agents (block-chain version)
-- statement:
--   A sparse directed graph that encodes the monotonicity constraints of a two-agent instance, a block-chain variant of the graph $DG(v)$ built by the DG preprocessing procedure.
--
--   There are $N$ *real* vertices $0,\dots,N-1$ (in the application, the $k^2$ signal profiles). Each real vertex $x$ carries a *row group* $g_R(x)\in\mathbb Z$ and *row value* $v_R(x)\in\mathbb Q$, and a *column group* $g_C(x)$ and *column value* $v_C(x)$. The *constraint graph* has an arc $x\to y$ between real vertices when
--   $$
--   \bigl(g_R(x)=g_R(y)\ \wedge\ v_R(x)<v_R(y)\bigr)\ \vee\ \bigl(g_C(x)=g_C(y)\ \wedge\ v_C(x)<v_C(y)\bigr).
--   $$
--
--   The gate graph replaces the up to quadratically many arcs inside a group by a chain of dummy vertices. Let $P_R$ list the real vertices sorted by group and, inside a group, by value (formally, sorted by $g_R+v_R$ with $0<v_R<1$), and $P_C$ likewise for columns. There are $N$ *row gates* $N+j$ and $N$ *column gates* $2N+j$, one for each position $j$. Every vertex has at most two successors:
--
--   1. a real vertex at row position $i$ points to the row gate $N+q$, where $q>i$ is the first position of its row group with a strictly larger row value (if any), and likewise to a column gate $2N+q'$;
--   2. row gate $N+j$ points to the real vertex $P_R[j]$ and to the next row gate $N+j+1$ when position $j+1$ is in the same group; column gates likewise.
--
--   So every vertex has out-degree at most $2$ and the graph has $3N$ vertices. `SA` and `SB` are the two successor slots ($-1$ meaning none), `E` the arc relation, `arcI` the constraint graph, and `Ok` the well-formedness conditions ($P_R,P_C$ are duplicate-free lists of exactly the vertices $0,\dots,N-1$, sorted as described).
--
--   **Formalization Note** `gnext P grp val j` computes the first later position of the same group with a strictly larger value; the paper merges equal values into blocks and adds one dummy vertex between consecutive blocks, which yields the same reachability between real vertices.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Section 4.2.1, DG preprocessing procedure (p. 18) and the connectivity claim after Lemma 4.9 (p. 19)

import Mathlib

/-! # Gate graph for two agents (block-chain version of the DG procedure)

Loiseau, Mauras and Xu, *Complexity of Auctions with Interdependence*, arXiv:2603.18668v1,
Section 4.2.1, DG preprocessing procedure (p. 18) and the connectivity claim after Lemma 4.9
(p. 19). Real vertices `[0,N)`; row gates `[N,2N)` and column gates `[2N,3N)`, one per position of
the row order `PR` / column order `PC`. Each vertex has two successor slots `SA`, `SB`
(`-1` = none). -/

namespace InterdepComplexity.P410

section
variable (P : List ℤ) (grp : ℤ → ℤ) (val : ℤ → ℚ)

/-- First later position in the same group with a strictly larger value (backward scan). -/
def gnext (j : ℕ) : Option ℕ :=
  if h : j + 1 < P.length then
    if grp P[j + 1] = grp (P[j]'(by omega)) then
      if val (P[j]'(by omega)) < val P[j + 1] then some (j + 1) else gnext (j + 1)
    else none
  else none
termination_by P.length - j

/-- Sorted by the key `grp + val`, with `val ∈ (0, 1)`. -/
structure Chain : Prop where
  sorted : P.Pairwise (fun a b => (grp a : ℚ) + val a ≤ grp b + val b)
  pos : ∀ x ∈ P, 0 < val x
  lt1 : ∀ x ∈ P, val x < 1

end

/-! ## The whole graph: real vertices `[0,N)`, row gates `[N,2N)`, column gates `[2N,3N)` -/

/-- Gate id of an optional position. -/
def gate (G : ℕ) : Option ℕ → ℤ
  | some q => ((G + q : ℕ) : ℤ)
  | none => -1

/-- Next gate in the chain (same group) or `-1`. -/
def chainNext (Q : List ℤ) (grp : ℤ → ℤ) (G j : ℕ) : ℤ :=
  if j + 1 < Q.length ∧ grp (Q.getD (j + 1) 0) = grp (Q.getD j 0) then ((G + j + 1 : ℕ) : ℤ) else -1

/-- Data of the gate graph: `N` real vertices, the row order `PR` with group `gR` and value `vR`,
the column order `PC` with group `gC` and value `vC`. -/
structure GS where
  N : ℕ
  PR : List ℤ
  PC : List ℤ
  gR : ℤ → ℤ
  vR : ℤ → ℚ
  gC : ℤ → ℤ
  vC : ℤ → ℚ

namespace GS

variable (g : GS)

/-- First successor slot. -/
def SA (u : ℕ) : ℤ :=
  if u < g.N then gate g.N (gnext g.PR g.gR g.vR (g.PR.idxOf (u : ℤ)))
  else if u < 2 * g.N then g.PR.getD (u - g.N) (-1)
  else if u < 3 * g.N then g.PC.getD (u - 2 * g.N) (-1)
  else -1

/-- Second successor slot. -/
def SB (u : ℕ) : ℤ :=
  if u < g.N then gate (2 * g.N) (gnext g.PC g.gC g.vC (g.PC.idxOf (u : ℤ)))
  else if u < 2 * g.N then chainNext g.PR g.gR g.N (u - g.N)
  else if u < 3 * g.N then chainNext g.PC g.gC (2 * g.N) (u - 2 * g.N)
  else -1

/-- Arcs of the graph. -/
def E (u w : ℕ) : Prop := g.SA u = (w : ℤ) ∨ g.SB u = (w : ℤ)

/-- Arcs of the constraint graph on vertex indices. -/
def arcI (x y : ℕ) : Prop :=
  x < g.N ∧ y < g.N ∧ ((g.gR x = g.gR y ∧ g.vR x < g.vR y) ∨ (g.gC x = g.gC y ∧ g.vC x < g.vC y))

/-- Well-formedness: `PR`, `PC` are permutations of `[0,N)`, each sorted as a `Chain`. -/
structure Ok : Prop where
  lR : g.PR.length = g.N
  lC : g.PC.length = g.N
  ndR : g.PR.Nodup
  ndC : g.PC.Nodup
  memR : ∀ x : ℕ, x < g.N → (x : ℤ) ∈ g.PR
  memC : ∀ x : ℕ, x < g.N → (x : ℤ) ∈ g.PC
  rngR : ∀ y ∈ g.PR, 0 ≤ y ∧ y < g.N
  rngC : ∀ y ∈ g.PC, 0 ≤ y ∧ y < g.N
  chR : Chain g.PR g.gR g.vR
  chC : Chain g.PC g.gC g.vC

end GS

end InterdepComplexity.P410


