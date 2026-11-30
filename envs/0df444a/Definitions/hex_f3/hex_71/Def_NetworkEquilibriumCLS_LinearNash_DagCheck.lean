-- Prove2me | Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck
-- name    : NetworkEquilibriumCLS_LinearNash_DagCheck
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:10:33.960938+00:00
-- url     : https://prove2.me/theorems/f3716649-1416-52fc-b8b3-55408b78a27e
-- title:
--   A polynomial-time checker for Nash equilibria of acyclic linear network congestion games
-- statement:
--   A concrete, list-level **solution checker** for exact mixed Nash equilibria of linear network congestion games on directed acyclic networks without parallel edges.
--
--   The input is a pair of bit strings $(x,y)$ and an exponent $k$. The checker `dagCheck k x y` returns `true` exactly when all of the following tests pass.
--
--   1. **Instance parsing.** $x$ is parsed (with the self-delimiting LinearNash codec) into a vertex count $V$, an edge list $(t_e,h_e,\alpha_e)_{e<E}$ and a player list $(s_i,t_i)_{i<n}$, and re-encoding the parse gives back $x$ exactly; moreover $V>0$, $n>0$ and all endpoints are $<V$.
--   2. **Network tests.** All coefficients satisfy $\alpha_e\ge 0$; there are no parallel edges; the graph is acyclic (tested by $V^2$ rounds of the longest-path relaxation $r(v)\leftarrow\max(r(v),\max_{h_e=v} r(t_e)+1)$ and requiring $r(t_e)<r(h_e)$ for every edge); every sink $t_i$ is reachable from $s_i$ (by $V$ rounds of Bellman–Ford).
--   3. **Answer parsing.** $y$ is parsed as a list, one per player, of entries $(P,p)$ consisting of an edge list $P$ and a rational probability $p$; re-encoding gives $y$, and there is one list per player.
--   4. **Mixed strategies.** Every edge list is a simple $s_i$–$t_i$ path, every $p\ge0$, and the probabilities of player $i$ sum to $1$.
--   5. **Nash test.** With $\mu_j(e)$ the probability that player $j$ uses edge $e$, the expected cost of player $i$ must not exceed the shortest $s_i$–$t_i$ path distance for edge weights
--   $$w_i(e)=\alpha_e\Big(1+\sum_{j\ne i}\mu_j(e)\Big).$$
--   All quantities are scaled to natural numbers by the products $D_\alpha=\prod_e\mathrm{den}(\alpha_e)$ and $D_p=\prod\mathrm{den}(p)$ of the denominators, and the shortest path is computed by Bellman–Ford.
--   6. **Length bound.** $|y|\le(|x|+1)^k+k$.
--
--   The function `dataOf G` gives the parsed data of a network game $G$. This checker is used to show that the bounded DAG network congestion search problem has a polynomial-time checkable solution relation, as needed for membership in $\mathsf{TFNP}$-type classes.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): Network-Congestion-Nash restricted to directed acyclic networks with linear latencies is a total search problem whose solutions are checkable in polynomial time

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

/-!
# A list-level polynomial-time checker for exact equilibria of acyclic linear network congestion games

`dagCheck k x y` decides whether `x` encodes a valid acyclic linear network congestion game without
parallel edges and `y` encodes an exact Nash equilibrium of it of length at most `(|x|+1)^k + k`.
Everything is computed on plain lists, naturals and rationals:

* parsing `x` / `y` with the LinearNash codec parsers, followed by a re-encoding check;
* acyclicity via `V*V` rounds of longest-path ranks (`rankStep`);
* reachability and best deviations via `V` rounds of Bellman–Ford (`bfStep`) on natural weights;
* the Nash test in integer arithmetic, after scaling all rationals by the products `Dα`, `Dp` of the
  denominators of the coefficients and of the probabilities.
-/

set_option autoImplicit false

namespace NetworkEquilibriumCLS.LinearNash.DagCheck

open LinearChoresCLS.Codec

/-- `(vertices, edges (tail, head, α), players (source, sink))`. -/
abbrev NData := ℕ × List (ℕ × ℕ × ℚ) × List (ℕ × ℕ)
/-- One list of `(edge-index list, probability)` entries per player. -/
abbrev AData := List (List (List ℕ × ℚ))

/-! ### Parsing and printing -/

def edgeEnc (e : ℕ × ℕ × ℚ) : List Bool := encNat e.1 ++ encNat e.2.1 ++ encRat e.2.2
def plEnc (p : ℕ × ℕ) : List Bool := encNat p.1 ++ encNat p.2
def entryEnc (en : List ℕ × ℚ) : List Bool := encList encNat en.1 ++ encRat en.2

def edgeVal (w : List Bool) : ℕ × ℕ × ℚ := (natVal w, natVal (natRest w), ratVal (natRest (natRest w)))
def edgeRest (w : List Bool) : List Bool := ratRest (natRest (natRest w))
def plVal (w : List Bool) : ℕ × ℕ := (natVal w, natVal (natRest w))
def plRest (w : List Bool) : List Bool := natRest (natRest w)
def natsOf (w : List Bool) : List ℕ × List Bool := listOf natVal natRest w
def entryVal (w : List Bool) : List ℕ × ℚ := ((natsOf w).1, ratVal (natsOf w).2)
def entryRest (w : List Bool) : List Bool := ratRest (natsOf w).2
def entriesOf (w : List Bool) : List (List ℕ × ℚ) × List Bool := listOf entryVal entryRest w

def nparse (x : List Bool) : NData :=
  ((natsOf x).1.length, (listOf edgeVal edgeRest (natsOf x).2).1,
    (listOf plVal plRest (listOf edgeVal edgeRest (natsOf x).2).2).1)

def nprint (d : NData) : List Bool :=
  encList encNat (List.range d.1) ++ encList edgeEnc d.2.1 ++ encList plEnc d.2.2

def aparse (y : List Bool) : AData :=
  (listOf (fun w => (entriesOf w).1) (fun w => (entriesOf w).2) y).1

def aprint (a : AData) : List Bool := encList (encList entryEnc) a

/-! ### Accessors -/

def nV (d : NData) : ℕ := d.1
def nE (d : NData) : ℕ := d.2.1.length
def nP (d : NData) : ℕ := d.2.2.length
def eT (d : NData) (e : ℕ) : ℕ := (d.2.1.getD e (0, 0, 0)).1
def eH (d : NData) (e : ℕ) : ℕ := (d.2.1.getD e (0, 0, 0)).2.1
def eA (d : NData) (e : ℕ) : ℚ := (d.2.1.getD e (0, 0, 0)).2.2
def pS (d : NData) (i : ℕ) : ℕ := (d.2.2.getD i (0, 0)).1
def pT (d : NData) (i : ℕ) : ℕ := (d.2.2.getD i (0, 0)).2

/-- Indices in range: tails/heads/sources/sinks below `V`, at least one vertex and one player. -/
def nshape (d : NData) : Bool :=
  decide (0 < nV d) && decide (0 < nP d) &&
    (List.range (nE d)).all (fun e => decide (eT d e < nV d) && decide (eH d e < nV d)) &&
    (List.range (nP d)).all (fun i => decide (pS d i < nV d) && decide (pT d i < nV d))

/-- Pairwise distinct entries of a list of naturals (double loop). -/
def nodupB (l : List ℕ) : Bool :=
  (List.range l.length).all fun a => (List.range l.length).all fun b =>
    a == b || l.getD a 0 != l.getD b 0

/-! ### Graph algorithms -/

/-- One round of longest-path ranks. -/
def rankStep (d : NData) (r : List ℕ) : List ℕ :=
  (List.range (nV d)).map fun v =>
    ((List.range (nE d)).map fun e => if eH d e = v then r.getD (eT d e) 0 + 1 else 0).foldl max
      (r.getD v 0)

def ranks (d : NData) : List ℕ := (rankStep d)^[nV d * nV d] (List.replicate (nV d) 0)

/-- Acyclicity test: the ranks after `V*V` rounds strictly increase along every edge. -/
def dagOK (d : NData) : Bool :=
  (List.range (nE d)).all fun e => decide ((ranks d).getD (eT d e) 0 < (ranks d).getD (eH d e) 0)

/-- No parallel edges. -/
def simpleOK (d : NData) : Bool :=
  (List.range (nE d)).all fun e => (List.range (nE d)).all fun f =>
    e == f || !(eT d e == eT d f && eH d e == eH d f)

def alphaOK (d : NData) : Bool := (List.range (nE d)).all fun e => decide (0 ≤ eA d e)

/-- One Bellman–Ford round with natural edge weights `w`. -/
def bfStep (d : NData) (w : ℕ → ℕ) (dist : List ℕ) : List ℕ :=
  (List.range (nV d)).map fun v =>
    ((List.range (nE d)).map fun e => if eH d e = v then dist.getD (eT d e) 0 + w e else dist.getD v 0).foldl
      min (dist.getD v 0)

/-- Distances from `s` after `V` rounds; `M` plays the role of `∞`. -/
def bf (d : NData) (w : ℕ → ℕ) (s M : ℕ) : List ℕ :=
  (bfStep d w)^[nV d] ((List.range (nV d)).map fun v => if v = s then 0 else M)

def reachOK (d : NData) : Bool :=
  (List.range (nP d)).all fun i => decide ((bf d (fun _ => 0) (pS d i) 1).getD (pT d i) 1 = 0)

def netOK (d : NData) : Bool := alphaOK d && simpleOK d && dagOK d && reachOK d

/-! ### Answers -/

def entries (a : AData) (i : ℕ) : List (List ℕ × ℚ) := a.getD i []

/-- `es` is a simple path of player `i`: edge indices in range, consecutive, distinct vertices. -/
def pathOK (d : NData) (i : ℕ) (es : List ℕ) : Bool :=
  es.all (fun e => decide (e < nE d)) &&
    (List.range es.length).all (fun j =>
      decide (eT d (es.getD j 0) = (pS d i :: es.map (eH d)).getD j 0)) &&
    nodupB (pS d i :: es.map (eH d)) &&
    decide ((pS d i :: es.map (eH d)).getLast? = some (pT d i))

/-- Product of the denominators of the coefficients. -/
def dA (d : NData) : ℕ := ((List.range (nE d)).map fun e => (eA d e).den).prod
/-- Product of the denominators of all probabilities. -/
def dP (a : AData) : ℕ := (a.flatten.map fun en => en.2.den).prod

/-- `q * D` as a natural number, for `0 ≤ q` with `q.den ∣ D`. -/
def scaleN (q : ℚ) (D : ℕ) : ℕ := q.num.toNat * (D / q.den)

/-- Scaled probability that player `j` uses edge `e`. -/
def useN (a : AData) (j e : ℕ) : ℕ :=
  ((entries a j).map fun en => if e ∈ en.1 then scaleN en.2 (dP a) else 0).sum

/-- Scaled weight of edge `e` for player `i`: `α_e (1 + Σ_{j≠i} μ_j(e)) · Dα · Dp`. -/
def wN (d : NData) (a : AData) (i e : ℕ) : ℕ :=
  scaleN (eA d e) (dA d) *
    (dP a + (((List.range (nP d)).filter (· ≠ i)).map fun j => useN a j e).sum)

/-- Scaled cost of an edge list for player `i`. -/
def costN (d : NData) (a : AData) (i : ℕ) (es : List ℕ) : ℕ := (es.map (wN d a i)).sum

/-- Scaled best-deviation cost of player `i` (a shortest path in the DAG). -/
def bestN (d : NData) (a : AData) (i : ℕ) : ℕ :=
  (bf d (wN d a i) (pS d i) (1 + ((List.range (nE d)).map (wN d a i)).sum)).getD (pT d i) 0

/-- Scaled expected cost of player `i`. -/
def expN (d : NData) (a : AData) (i : ℕ) : ℕ :=
  ((entries a i).map fun en => scaleN en.2 (dP a) * costN d a i en.1).sum

def ansOK (d : NData) (a : AData) : Bool :=
  (List.range (nP d)).all fun i =>
    (entries a i).all (fun en => pathOK d i en.1 && decide (0 ≤ en.2)) &&
      decide (((entries a i).map Prod.snd).sum = 1) &&
      decide (expN d a i ≤ dP a * bestN d a i)

/-- The checker. -/
def dagCheck (k : ℕ) (x y : List Bool) : Bool :=
  decide (nprint (nparse x) = x) && nshape (nparse x) && netOK (nparse x) &&
    decide (aprint (aparse y) = y) && decide ((aparse y).length = nP (nparse x)) &&
    ansOK (nparse x) (aparse y) && decide (y.length ≤ (x.length + 1) ^ k + k)

/-- The list-level data of a network game (the parse of its encoding). -/
def dataOf (G : Network) : NData :=
  (G.vertices, List.ofFn (fun e => ((G.tail e).val, (G.head e).val, G.alpha e)),
    List.ofFn (fun i => ((G.source i).val, (G.sink i).val)))

end NetworkEquilibriumCLS.LinearNash.DagCheck


