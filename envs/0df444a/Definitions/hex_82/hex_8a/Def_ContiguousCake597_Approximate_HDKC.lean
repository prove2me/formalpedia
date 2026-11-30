-- Prove2me | Definitions.hex_82.hex_8a.Def_ContiguousCake597_Approximate_HDKC
-- name    : ContiguousCake597_Approximate_HDKC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:34.099089+00:00
-- url     : https://prove2.me/theorems/828a6e5f-7d9f-4d71-bbef-49f716898f41
-- title:
--   Compiling a Kleene gate network into a threshold graph
-- statement:
--   Given a Kleene gate network with $n$ nodes, the threshold graph has $11n+1$ vertices:
--   - node vertices $0,\dots,n-1$;
--   - six gadget vertices per node;
--   - two copy-chain vertices per input slot;
--   - one isolated dummy vertex.
--
--   The gates are replaced by threshold gadgets: NOT is a single edge, NOR has two in-edges, AND is $\mathrm{NOR}(\neg a,\neg b)$, OR is $\neg\mathrm{NOR}$, COPY is $\neg\neg$, and a PURIFY pair becomes the PURIFY gadget $u\to a\to b\to d\to w$ with $c=\mathrm{NOR}(u,b)$ and $v=\neg c$.
--
--   When a node is used several times, it feeds a chain of double negations, so every vertex has out-degree at most $2$. The adjacency is given by an explicit in-neighbour list of length at most $2$ for each vertex.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos, Pure-Circuit: Tight Inapproximability for PPAD, arXiv:2209.15149v3, §3.2 (reduction StrongSperner → Pure-Circuit, Lemmas 3.2–3.6) and §4.5.2 (Theorem 4.23, threshold games); cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_00.hex_1b.Def_ContiguousCake597_Approximate_HDTypes

namespace ContiguousCake597.Approximate.HD

/-! ## HC1 compiler. `n = gs.length`. Vertices (total `11 n + 1`):
* `k`               (k < n)  : node vertex of node k (its value decodes to x k);
* `n + 6 k + i`     (i < 6)  : gadget vertex `G k i` of node k;
* `7 n + 2 j`       (j < 2n) : chain NOT vertex `M j` of slot j;
* `7 n + 2 j + 1`   (j < 2n) : chain copy vertex `T j` of slot j;
* `11 n`                     : dummy (no edges).
Slot `2k + i` is the i-th input of gate k (`kslot`). The tap of slot j is the node vertex of
its source if j is the first slot with that source, otherwise `T j = not (M j)`,
`M j = not (tap (previous slot with the same source))`. Edges `u → v` iff `u ∈ kin gs v`. -/

/-- Source of slot `j` (input `j % 2` of gate `j / 2`). -/
def kslot (gs : List KG) (j : ℕ) : Option ℕ :=
  match gs[j / 2]? with
  | some (.not a) => if j % 2 = 0 then some a else none
  | some (.copy a) => if j % 2 = 0 then some a else none
  | some (.purA a) => if j % 2 = 0 then some a else none
  | some (.nor a b) => if j % 2 = 0 then some a else some b
  | some (.and a b) => if j % 2 = 0 then some a else some b
  | some (.or a b) => if j % 2 = 0 then some a else some b
  | _ => none

/-- Largest `i < m` with `kslot gs i = some a`. -/
def kprvAux (gs : List KG) (a : ℕ) : ℕ → Option ℕ
  | 0 => none
  | m + 1 => if kslot gs m = some a then some m else kprvAux gs a m

/-- Previous slot with the same source. -/
def kprv (gs : List KG) (j : ℕ) : Option ℕ :=
  match kslot gs j with
  | none => none
  | some a => kprvAux gs a j

def kG (gs : List KG) (k i : ℕ) : ℕ := gs.length + 6 * k + i
def kM (gs : List KG) (j : ℕ) : ℕ := 7 * gs.length + 2 * j
def kT (gs : List KG) (j : ℕ) : ℕ := 7 * gs.length + 2 * j + 1

/-- The vertex carrying the value of slot `j`. -/
def ktap (gs : List KG) (j : ℕ) : ℕ :=
  match kprv gs j with
  | none => (kslot gs j).getD 0
  | some _ => kT gs j

/-- In-neighbours of node vertex `k`. -/
def kinNode (gs : List KG) (k : ℕ) : List ℕ :=
  match gs[k]? with
  | some (.not _) => [ktap gs (2 * k)]
  | some (.copy _) => [kG gs k 0]
  | some (.nor _ _) => [ktap gs (2 * k), ktap gs (2 * k + 1)]
  | some (.and _ _) => [kG gs k 0, kG gs k 2]
  | some (.or _ _) => [kG gs k 0]
  | some (.purA _) => [kG gs k 4]
  | some (.purB _) => if 1 ≤ k then [kG gs (k - 1) 5] else []
  | _ => []

/-- In-neighbours of gadget vertex `G k i`. -/
def kinG (gs : List KG) (k i : ℕ) : List ℕ :=
  match gs[k]? with
  | some (.copy _) => if i = 0 then [ktap gs (2 * k)] else []
  | some (.and _ _) =>
      if i = 0 then [ktap gs (2 * k)] else if i = 2 then [ktap gs (2 * k + 1)] else []
  | some (.or _ _) => if i = 0 then [ktap gs (2 * k), ktap gs (2 * k + 1)] else []
  | some (.purA _) =>
      if i = 0 then [ktap gs (2 * k)] else if i = 1 then [kG gs k 0]
      else if i = 2 then [kG gs k 1] else if i = 3 then [kG gs k 2]
      else if i = 4 then [kG gs k 3] else if i = 5 then [kG gs k 1, kG gs k 3] else []
  | _ => []

/-- In-neighbours of chain vertex `M j`. -/
def kinM (gs : List KG) (j : ℕ) : List ℕ :=
  match kprv gs j with
  | none => []
  | some j' => [ktap gs j']

/-- In-neighbours of vertex `v`. -/
def kin (gs : List KG) (v : ℕ) : List ℕ :=
  let n := gs.length
  if v < n then kinNode gs v
  else if v < 7 * n then kinG gs ((v - n) / 6) ((v - n) % 6)
  else if v < 11 * n then
    (if (v - 7 * n) % 2 = 0 then kinM gs ((v - 7 * n) / 2) else [kM gs ((v - 7 * n) / 2)])
  else []

def kcompile (gs : List KG) : HZTractability.ThrGraph where
  n := 11 * gs.length + 1
  adj := fun u v => decide (u.val ∈ kin gs v.val)

def kidx (gs : List KG) (k : ℕ) : Fin (kcompile gs).n :=
  ⟨min k (11 * gs.length), by show min k (11 * gs.length) < 11 * gs.length + 1; omega⟩

end ContiguousCake597.Approximate.HD


