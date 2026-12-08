-- Prove2me | Definitions.hex_26.hex_fd.Def_ParSparseBlossom_SparseBlossom
-- name    : ParSparseBlossom_SparseBlossom
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:41.377474+00:00
-- url     : https://prove2.me/theorems/26fd902c-1ee9-580a-9462-38154ca5a195
-- title:
--   Sparse-blossom dynamics: nodes, regions, events (a)-(g), tie-breaking, runs, matching results and SB clusters
-- statement:
--   A mathematical model of sparse blossom on a weighted graph with boundary.
--
--   **State.** A node is a regular node (an active detector $v$ with radius $y$) or a blossom (radius $y$ and a blossom cycle of children $c_0,\dots,c_{n-1}$, each with the tight connection $(a_i,b_i)$, $a_i\in c_i$, $b_i\in c_{i+1}$). The region radius $\mathrm{cover}(v)$ of a detector is the sum of the radii from its top-level node down to $v$. A state is a set of top-level nodes, each **outer** (growing, rate $+1$; a tree root or with the matched edge to its inner parent), **inner** (shrinking, rate $-1$; tree edge to its outer parent, matched edge to its outer child) or **matched** (frozen; to another node or to the boundary).
--
--   **Events** (Sec. S1, p. 18). The regions of detectors $u$ (in an outer node) and $v$ (in another outer or matched node) collide when $d_V(u,v)\le\mathrm{cover}(u)+\mathrm{cover}(v)$; an outer region hits the boundary when $d_V(u,V_{bd})\le\mathrm{cover}(u)$; an inner node of radius $0$ implodes. Processing: (a) tree hits match: the matched pair joins the tree; (b) tree hits tree: both trees are augmented and become matches; (c) tree hits itself: a blossom forms from the tree cycle through the lowest common ancestor; (d) an inner blossom of radius 0 shatters (the even path of its cycle between entry and base joins the tree, the rest is matched in pairs); (e) an inner regular node of radius 0: its parent, the node and its child form a blossom; (f) tree hits boundary: augmentation to the boundary; (g) tree hits a boundary match: augmentation, the node is rematched to the tree.
--
--   **Runs.** A tie-breaking rule is an injective ranking $\rho$ of event keys. At each integer time the enabled event of least rank is processed until none is enabled; then outer radii grow by 1 and inner radii shrink by 1. The run stops at the first time with no outer or inner node; `stopTime`, `finalState`, `GlobalFinal` (global sparse blossom from one singleton tree per detection event). `MatchingResult` reads the matched pairs off a stopped state, expanding blossoms recursively; `predictedFlip` adds the observable labels along chosen paths.
--
--   **Regions and SB clusters** (Definitions S17-S18). A mono-edge is a unit segment $[i,i+1]$ of an edge; it is explored by the region of $u$ once the region has traversed it from one end. SB clusters start as singletons and merge when a collision event between their regions is processed; an SB cluster's elements are its active detectors and the vertices and mono-edges its regions have explored; it is valid when none of its detectors is in an outer or inner node.
--
--   **Formalization Note** Even integer weights make all radii natural numbers and all events occur at integer times. This is the primal-dual blossom dynamics of Sec. S1 with uniform dual change $\delta=1$; the flooder events ARRIVE and LEAVE are implementation details and not modelled.
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Results, p. 4; Supplementary Information S1, pp. 17-18; Definitions S17-S18, p. 27; Ref. [20]

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

/-!
The sparse-blossom dynamics (Mikami, Yamasaki, *Sparse-Blossom Decoding in `o(1)` Time*,
arXiv:2609.12262v1, Results p. 4; Supplementary Information S1, pp. 17-18; Definitions S17-S18 and
Lemma S19, p. 27; Ref. [20] (Higgott, Gidney)).

**Model.** Sparse blossom is the blossom algorithm in which every alternating tree changes its dual
variables by the same amount `δ = 1` per unit of algorithmic time (S14), with the dual variables
represented geometrically by graph-fill regions. A *node* is a regular node (an active detector,
`Node.leaf v y`) or a blossom (`Node.blossom y cyc`), whose blossom cycle `cyc` lists its children
`c_0, …, c_{n-1}` in cyclic order, each with the tight connection `(a_i, b_i)`, `a_i ∈ c_i`,
`b_i ∈ c_{i+1 mod n}` (detectors). `y` is the node's radius (dual variable). The radius of a region
around an active detector `v`, its *cover* `cover(v)`, is the sum of the radii of the nodes on the
chain from the top-level node down to `v`; the graph-fill region of a top-level node is the set of
points within `cover(v)` of its detectors `v`.

A *state* is the set of top-level (active) nodes, each with a status: `outer` (growing, rate `+1`;
`par = none` for a tree root, `par = some (a, b)` for the matched edge to its inner parent),
`inner` (shrinking, rate `-1`; `par` the tree edge to its outer parent, `child` the matched edge to
its outer child) or `matched` (frozen, rate `0`; matched to the node containing `b` via `(a, some b)`,
or to the boundary via `(a, none)`). Nodes are addressed through the detectors they contain.

**Events (S1, p. 18).** Two regions collide when the shortest-path distance between two detectors
`u, v` of different top-level nodes reaches `cover(u) + cover(v)` (slack `0`); a region hits the
boundary when `d_V(u, V_bd) ≤ cover(u)`. An outer node colliding with (a) a matched node (match to
a node): the matched pair joins the tree; (b) an outer node of another tree: augmentation, both
trees become matches; (c) an outer node of the same tree: a blossom forms from the tree cycle;
(d) an inner blossom of radius `0` shatters (expansion: the even path of its cycle between the entry
and the base joins the tree, the rest is matched in pairs); (e) an inner regular node of radius `0`:
its parent, the node and its child form a blossom; (f) the boundary: augmentation to the boundary;
(g) a node matched to the boundary: augmentation, the node is rematched to the tree.

**Tie-breaking.** Events are keyed by `EvKey` (a colliding detector pair, a detector hitting the
boundary, an imploding node). A tie-breaking rule is a ranking `ρ : EvKey V → ℕ`; at each integer
time the enabled event of least rank is processed, then the enabled events are recomputed, until
none is enabled; then every outer radius grows by `1` and every inner radius shrinks by `1`. The
run stops at the first time at which no alternating tree (no outer or inner node) remains.
Weights are even integers (p. 4), so radii are natural numbers and events occur at integer times.

**Regions.** A mono-edge (Definition S17) is a unit segment `[i, i+1]` of an edge `{a, b}`
measured from `a`. It is explored by the region of detector `u` when the region has traversed it
from one of its ends. SB clusters (Definition S18) start as singletons and merge when a collision
event between regions of different clusters is processed (one region is always growing).
-/

set_option autoImplicit false

open scoped ENNReal

namespace ParSparseBlossom

/-- Sparse-blossom nodes: a regular node `leaf v y` (active detector `v`, radius `y`) or a blossom
`blossom y cyc` with radius `y` and blossom cycle `cyc = [(c_0, a_0, b_0), …]`, where `a_i ∈ c_i`
and `b_i ∈ c_{i+1 mod n}` are the detectors of the tight connection between consecutive children. -/
inductive Node (V : Type*) where
  | leaf (v : V) (y : ℕ)
  | blossom (y : ℕ) (cyc : List (Node V × V × V))

namespace Node

variable {V : Type*}

/-- The radius (dual variable) of a node. -/
def y : Node V → ℕ
  | .leaf _ y => y
  | .blossom y _ => y

/-- Replace the radius of a node. -/
def setY : Node V → ℕ → Node V
  | .leaf v _, n => .leaf v n
  | .blossom _ c, n => .blossom n c

/-- `Mem v n`: the active detector `v` belongs to the node `n`. -/
inductive Mem (v : V) : Node V → Prop
  | leaf (y : ℕ) : Mem v (.leaf v y)
  | child {y : ℕ} {cyc : List (Node V × V × V)} {c : Node V} {a b : V} :
      (c, a, b) ∈ cyc → Mem v c → Mem v (.blossom y cyc)

/-- `Cover v n r`: the region radius of detector `v` inside the node `n` is `r`, the sum of the
radii of the nodes from `n` down to the regular node of `v`. -/
inductive Cover (v : V) : Node V → ℕ → Prop
  | leaf (y : ℕ) : Cover v (.leaf v y) y
  | child {y r : ℕ} {cyc : List (Node V × V × V)} {c : Node V} {a b : V} :
      (c, a, b) ∈ cyc → Cover v c r → Cover v (.blossom y cyc) (r + y)

end Node

/-- Status of a top-level node: outer (growing), inner (shrinking) or matched (frozen). -/
inductive Status (V : Type*) where
  | outer (par : Option (V × V))
  | inner (par : V × V) (child : V × V)
  | matched (m : V × Option V)

/-- A top-level (active) node with its status. -/
structure TopNode (V : Type*) where
  node : Node V
  st : Status V

/-- A sparse-blossom state: the set of top-level nodes. -/
abbrev SBState (V : Type*) := Set (TopNode V)

/-- Event keys: a collision of the regions of detectors `u` (in an outer node) and `v`, the region
of `u` hitting the boundary, or the implosion of a node. -/
inductive EvKey (V : Type*) where
  | coll (u v : V)
  | bdry (u : V)
  | implode (n : Node V)

variable {V : Type*}

namespace TopNode

/-- The node is outer (growing). -/
def IsOuter (T : TopNode V) : Prop := ∃ p, T.st = .outer p

/-- The node is inner (shrinking). -/
def IsInner (T : TopNode V) : Prop := ∃ p c, T.st = .inner p c

/-- The node is matched (frozen). -/
def IsMatched (T : TopNode V) : Prop := ∃ m, T.st = .matched m

/-- The edge to the tree parent: the matched edge of a non-root outer node, the tree edge of an
inner node. -/
def parEdge (T : TopNode V) : Option (V × V) :=
  match T.st with
  | .outer p => p
  | .inner p _ => some p
  | .matched _ => none

end TopNode

/-- The detectors of a state. -/
def dets (s : SBState V) : Set V := {v | ∃ T ∈ s, Node.Mem v T.node}

open Classical in
/-- The top-level node containing the detector `v`. -/
noncomputable def topOf (s : SBState V) (v : V) : Option (TopNode V) :=
  if h : ∃ T ∈ s, Node.Mem v T.node then some (Classical.choose h) else none

/-- The region radius `cover(v)` of the detector `v` in the state `s`. -/
noncomputable def coverOf (s : SBState V) (v : V) : ℕ :=
  sInf {r | ∃ T ∈ s, Node.Cover v T.node r}

/-- The tree parent of a top-level node. -/
noncomputable def parentOf (s : SBState V) (T : TopNode V) : Option (TopNode V) :=
  match T.parEdge with
  | none => none
  | some (_, b) => topOf s b

/-- The path from a node up to the root of its tree (at most `n + 1` nodes). -/
noncomputable def pathUpAux (s : SBState V) : ℕ → TopNode V → List (TopNode V)
  | 0, T => [T]
  | n + 1, T =>
    match parentOf s T with
    | none => [T]
    | some P => T :: pathUpAux s n P

/-- The path `T = X_0, X_1, …, X_r = root` from `T` to the root of its alternating tree. -/
noncomputable def pathUp (s : SBState V) (T : TopNode V) : List (TopNode V) :=
  pathUpAux s s.ncard T

/-- The root of the alternating tree of `T`. -/
noncomputable def rootOf (s : SBState V) (T : TopNode V) : TopNode V := (pathUp s T).getLastD T

/-- New statuses along an augmenting path `X_1, X_2, …` (inner, outer, inner, …): each inner
node is matched with its tree parent through its tree edge. -/
def pathPairs : List (TopNode V) → List (TopNode V × Status V)
  | X1 :: X2 :: rest =>
    match X1.st with
    | .inner (a, b) _ => (X1, .matched (a, some b)) :: (X2, .matched (b, some a)) :: pathPairs rest
    | _ => []
  | _ => []

/-- Status of a node of a dissolved tree that is not on the augmenting path: it keeps its match. -/
def dissolveStatus : Status V → Status V
  | .outer (some (a, b)) => .matched (a, some b)
  | .inner _ (c, e) => .matched (c, some e)
  | st => st

open Classical in
/-- Augmentation of the tree of the outer node `T`, which becomes matched through `m`: the path
from `T` to the root is rematched and every node of the tree becomes frozen. -/
noncomputable def augment (s : SBState V) (T : TopNode V) (m : V × Option V) : SBState V :=
  let R := rootOf s T
  let pp := pathPairs (pathUp s T).tail
  (fun X =>
    if X = T then (⟨X.node, .matched m⟩ : TopNode V)
    else if h : ∃ st, (X, st) ∈ pp then ⟨X.node, Classical.choose h⟩
    else if (X.IsOuter ∨ X.IsInner) ∧ rootOf s X = R then ⟨X.node, dissolveStatus X.st⟩
    else X) '' s

open Classical in
/-- Blossom formation (events (c), (e)): the outer nodes `T1`, `T2` of the same tree are joined
by the tight connection `(u, v)`, `u ∈ T1`, `v ∈ T2`. The cycle runs from the lowest common
ancestor down to `T1`, across to `T2` and up again; the new blossom has radius `0` and takes the
place of the common ancestor in the tree. -/
noncomputable def formBlossom (s : SBState V) (T1 T2 : TopNode V) (u v : V) : SBState V :=
  let p1 := pathUp s T1
  let p2 := pathUp s T2
  let lca := (p1.find? (fun X => decide (X ∈ p2))).getD T2
  let pre1 := p1.takeWhile (fun X => decide (X ≠ lca))
  let pre2 := p2.takeWhile (fun X => decide (X ≠ lca))
  let downNodes := lca :: pre1.reverse
  let downEdges := pre1.reverse.filterMap (fun X => X.parEdge.map (fun e => (e.2, e.1))) ++ [(u, v)]
  let upEdges := pre2.filterMap TopNode.parEdge
  let cyc := (downNodes.zip downEdges ++ pre2.zip upEdges).map (fun p => (p.1.node, p.2))
  let B : TopNode V := ⟨.blossom 0 cyc, .outer lca.parEdge⟩
  insert B (s \ {X | X ∈ downNodes ∨ X ∈ pre2})

open Classical in
/-- Blossom shattering (event (d)): the inner blossom `B` with tree edge `(a, b)`, `a ∈ B`, and
matched edge `(c, e)`, `c ∈ B`, is expanded. Along its cycle, the even-length path from the child
containing `a` to the child containing `c` joins the tree (alternately inner and outer); the other
children are matched in consecutive pairs. -/
noncomputable def shatter (s : SBState V) (B : TopNode V) : SBState V :=
  match B.node, B.st with
  | .blossom _ cyc, .inner (a, b) (c, e) =>
    let n := cyc.length
    let i := cyc.findIdx (fun x => decide (Node.Mem a x.1))
    let j := cyc.findIdx (fun x => decide (Node.Mem c x.1))
    let L := (j + n - i) % n
    let fwd : Bool := decide (L % 2 = 0)
    let len := if fwd then L else n - L
    let idx : ℕ → ℕ := fun l => if fwd then (i + l) % n else (i + n * l - l) % n
    let get : ℕ → Node V × V × V := fun k => cyc.getD k (B.node, a, a)
    let stepEdge : ℕ → V × V := fun l =>
      if fwd then ((get (idx l)).2.1, (get (idx l)).2.2)
      else ((get (idx (l + 1))).2.2, (get (idx (l + 1))).2.1)
    let sw : V × V → V × V := fun p => (p.2, p.1)
    let pathSt : ℕ → Status V := fun l =>
      if l = 0 then .inner (a, b) (if len = 0 then (c, e) else stepEdge 0)
      else if l % 2 = 1 then .outer (some (sw (stepEdge (l - 1))))
      else .inner (sw (stepEdge (l - 1))) (if l = len then (c, e) else stepEdge l)
    let pathNodes : List (TopNode V) :=
      (List.range (len + 1)).map (fun l => ⟨(get (idx l)).1, pathSt l⟩)
    let restNodes : List (TopNode V) :=
      (List.range (n - 1 - len)).map (fun r =>
        let l := len + 1 + r
        if r % 2 = 0 then ⟨(get (idx l)).1, .matched ((stepEdge l).1, some (stepEdge l).2)⟩
        else ⟨(get (idx l)).1, .matched ((stepEdge (l - 1)).2, some (stepEdge (l - 1)).1)⟩)
    (s \ {B}) ∪ {X | X ∈ pathNodes ∨ X ∈ restNodes}
  | _, _ => s

open Classical in
/-- Event (a): the outer node `T` (detector `u`) hits the matched node `X` (detector `v`), matched
to `Y`; `X` becomes an inner child of `T` and `Y` an outer child of `X`. -/
noncomputable def attachMatch (s : SBState V) (X : TopNode V) (u v : V) : SBState V :=
  match X.st with
  | .matched (x, some y) =>
    match topOf s y with
    | some Y =>
      (fun Z => if Z = X then (⟨X.node, .inner (v, u) (x, y)⟩ : TopNode V)
        else if Z = Y then ⟨Y.node, .outer (some (y, x))⟩ else Z) '' s
    | none => s
  | _ => s

/-- The fresh initial state on the detection-event set `D`: one singleton tree (a regular outer
root of radius `0`) per active detector. -/
def fresh (D : Set V) : SBState V := {T | ∃ v ∈ D, T = ⟨.leaf v 0, .outer none⟩}

/-- One unit of growth: outer radii `+1`, inner radii `-1`, matched radii unchanged. -/
def growState (s : SBState V) : SBState V :=
  (fun T => match T.st with
    | .outer _ => (⟨T.node.setY (T.node.y + 1), T.st⟩ : TopNode V)
    | .inner _ _ => ⟨T.node.setY (T.node.y - 1), T.st⟩
    | .matched _ => T) '' s

/-- An unresolved alternating tree remains: some top-level node is outer or inner. -/
def HasTree (s : SBState V) : Prop := ∃ T ∈ s, T.IsOuter ∨ T.IsInner

/-- A tie-breaking rule: an injective ranking of event keys. -/
def IsTieRule (ρ : EvKey V → ℕ) : Prop := Function.Injective ρ

/-- A mono-edge (Definition S17): the unit segment `[i, i+1]` of the edge `{a, b}`, measured from
`a`. -/
structure MonoEdge (V : Type*) where
  a : V
  b : V
  i : ℕ

/-- Elements of SB clusters and of the extended/executing SB clusters: vertices and mono-edges. -/
abbrev Elt (V : Type*) := V ⊕ MonoEdge V

/-- A matching result: a set of matched pairs `s(some u, some v)` (two detectors) and
`s(some u, none)` (a detector matched to the boundary). -/
abbrev Matching (V : Type*) := Set (Sym2 (Option V))

/-- In the cycle `cyc` of a blossom entered at `x ∈ c_i`, `x'` is the vertex through which child
`c_k` is matched: `x` for `k = i`; for the other children, paired consecutively starting after
`c_i`, the endpoint of the connection to their partner. -/
def EntryAt (cyc : List (Node V × V × V)) (i : ℕ) (x : V) (k : ℕ) (x' : V) : Prop :=
  let n := cyc.length
  let r := (k + n - i) % n
  (r = 0 ∧ x' = x) ∨
  (r % 2 = 1 ∧ ∃ h : k < n, x' = (cyc[k]'h).2.1) ∨
  (r ≠ 0 ∧ r % 2 = 0 ∧ ∃ h : (k + n - 1) % n < n, x' = (cyc[(k + n - 1) % n]'h).2.2)

/-- The pair matched across the connection leaving child `c_k`, for a blossom entered at `c_i`. -/
def cyclePairs (cyc : List (Node V × V × V)) (i k : ℕ) : Matching V :=
  {p | ((k + cyc.length - i) % cyc.length) % 2 = 1 ∧
    ∃ h : k < cyc.length, p = s(some (cyc[k]'h).2.1, some (cyc[k]'h).2.2)}

/-- `NodePairs n x S`: expanding the node `n` whose external match enters at detector `x` gives the
internal matched pairs `S` (blossoms are expanded recursively). -/
inductive NodePairs : Node V → V → Matching V → Prop
  | leaf (v : V) (y : ℕ) : NodePairs (.leaf v y) v ∅
  | blossom (y : ℕ) (cyc : List (Node V × V × V)) (i : ℕ) (hi : i < cyc.length) (x : V)
      (hx : Node.Mem x (cyc[i]'hi).1) (ent : ℕ → V) (S : ℕ → Matching V)
      (hent : ∀ k, k < cyc.length → EntryAt cyc i x k (ent k))
      (hS : ∀ k (hk : k < cyc.length), NodePairs (cyc[k]'hk).1 (ent k) (S k)) :
      NodePairs (.blossom y cyc) x (⋃ k, ⋃ (_ : k < cyc.length), S k ∪ cyclePairs cyc i k)

/-- `MatchingResult s M`: the stopped state `s` (every top-level node matched) represents the
matching `M`: the top-level matched pairs together with the internal pairs of every expanded
blossom. -/
def MatchingResult (s : SBState V) (M : Matching V) : Prop :=
  ∃ S : TopNode V → Matching V,
    (∀ T ∈ s, ∃ x m, T.st = .matched (x, m) ∧ NodePairs T.node x (S T)) ∧
    M = ⋃ T ∈ s, (S T ∪ {p | ∃ x m, T.st = .matched (x, m) ∧ p = s(some x, m)})

/-- The predicted observable flip of a matching: every matched pair is joined by the edge set
`sel p` of a chosen path (for MWEM: a shortest path through the regions), and the observable
labels `obs` of these edges are added mod 2. -/
noncomputable def predictedFlip (obs : Sym2 V → ZMod 2) (sel : Sym2 (Option V) → Finset (Sym2 V))
    (M : Matching V) : ZMod 2 :=
  ∑ᶠ p ∈ M, ∑ e ∈ sel p, obs e

/-- Restriction of a state to the top-level nodes containing a detector of `S`. -/
def restrictTo (s : SBState V) (S : Set V) : SBState V :=
  {T | T ∈ s ∧ ∃ v, Node.Mem v T.node ∧ v ∈ S}

open Classical in
/-- Processing one event (S1 events (a)-(g)). -/
noncomputable def process (s : SBState V) : EvKey V → SBState V
  | .coll u v =>
    match topOf s u, topOf s v with
    | some T, some X =>
      if X.IsOuter then
        (if rootOf s T = rootOf s X then formBlossom s T X u v
         else augment (augment s T (u, some v)) X (v, some u))
      else
        match X.st with
        | .matched (_, some _) => attachMatch s X u v
        | .matched (_, none) =>
            (fun Z => if Z = X then (⟨X.node, .matched (v, some u)⟩ : TopNode V) else Z) ''
              augment s T (u, some v)
        | _ => s
    | _, _ => s
  | .bdry u =>
    match topOf s u with
    | some T => augment s T (u, none)
    | none => s
  | .implode n =>
    if h : ∃ T ∈ s, T.node = n ∧ T.IsInner then
      let T := Classical.choose h
      match T.node, T.st with
      | .leaf _ _, .inner (_, b) (_, e) =>
        match topOf s e, topOf s b with
        | some Q, some P => formBlossom s Q P e b
        | _, _ => s
      | .blossom _ _, _ => shatter s T
      | _, _ => s
    else s

namespace WGraph

variable (W : WGraph V)

/-- The distance `d_V(u, V_bd)` from a vertex to the boundary. -/
noncomputable def bdist (u : V) : ℝ≥0∞ := ⨅ b ∈ W.bd, W.vdist u b

/-- The enabled events of a state: a collision between an outer node and an outer or matched node
at slack `≤ 0`; an outer region reaching the boundary; an inner node of radius `0`. -/
def Enabled (s : SBState V) : EvKey V → Prop
  | .coll u v => ∃ T X, topOf s u = some T ∧ topOf s v = some X ∧ T ≠ X ∧ T.IsOuter ∧
      (X.IsOuter ∨ X.IsMatched) ∧
      W.vdist u v ≤ ((coverOf s u + coverOf s v : ℕ) : ℝ≥0∞)
  | .bdry u => ∃ T, topOf s u = some T ∧ T.IsOuter ∧ W.bdist u ≤ ((coverOf s u : ℕ) : ℝ≥0∞)
  | .implode n => ∃ T ∈ s, T.node = n ∧ T.IsInner ∧ n.y = 0

open Classical in
/-- The enabled event of least rank under the tie-breaking rule `ρ`. -/
noncomputable def nextEvent (ρ : EvKey V → ℕ) (s : SBState V) : Option (EvKey V) :=
  if h : ∃ k, W.Enabled s k then
    have h' : ∃ n, ∃ k, W.Enabled s k ∧ ρ k = n := ⟨_, Classical.choose h, Classical.choose_spec h, rfl⟩
    some (Classical.choose (Nat.find_spec h'))
  else none

/-- Processing up to `n` events at the current time, recording the processed keys. -/
noncomputable def settleAux (ρ : EvKey V → ℕ) (s : SBState V) : ℕ → SBState V × List (EvKey V)
  | 0 => (s, [])
  | n + 1 =>
    let p := settleAux ρ s n
    match W.nextEvent ρ p.1 with
    | none => p
    | some k => (process p.1 k, p.2 ++ [k])

/-- The events at the current time are exhausted after finitely many steps. -/
def Settles (ρ : EvKey V → ℕ) (s : SBState V) : Prop :=
  ∃ n, W.nextEvent ρ (W.settleAux ρ s n).1 = none

open Classical in
/-- All events at the current time processed (`none` if they never run out). -/
noncomputable def settle (ρ : EvKey V → ℕ) (s : SBState V) : Option (SBState V × List (EvKey V)) :=
  if h : W.Settles ρ s then some (W.settleAux ρ s (Nat.find h)) else none

open Classical in
/-- `W.run ρ s0 t`: the state at algorithmic time `t` (after the events at time `t`) and the lists
of events processed at times `0, …, t`, starting from the state `s0`. After the run has stopped the
state is unchanged. -/
noncomputable def run (ρ : EvKey V → ℕ) (s0 : SBState V) :
    ℕ → Option (SBState V × List (List (EvKey V)))
  | 0 => (W.settle ρ s0).map (fun p => (p.1, [p.2]))
  | t + 1 =>
    match run ρ s0 t with
    | none => none
    | some (s, ev) =>
      if HasTree s then (W.settle ρ (growState s)).map (fun p => (p.1, ev ++ [p.2]))
      else some (s, ev ++ [[]])

/-- The state at algorithmic time `t`. -/
noncomputable def stateAt (ρ : EvKey V → ℕ) (s0 : SBState V) (t : ℕ) : Option (SBState V) :=
  (W.run ρ s0 t).map Prod.fst

/-- The run stops: at some time no alternating tree remains. -/
def Stops (ρ : EvKey V → ℕ) (s0 : SBState V) : Prop :=
  ∃ t s, W.stateAt ρ s0 t = some s ∧ ¬ HasTree s

/-- The stopping time (`⊤` if the run never stops). -/
noncomputable def stopTime (ρ : EvKey V → ℕ) (s0 : SBState V) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ∃ s, W.stateAt ρ s0 t = some s ∧ ¬ HasTree s), (t : ℕ∞)

open Classical in
/-- The stopped state (`none` if the run never stops). -/
noncomputable def finalState (ρ : EvKey V → ℕ) (s0 : SBState V) : Option (SBState V) :=
  if h : W.Stops ρ s0 then W.stateAt ρ s0 (Nat.find h) else none

/-- `ExecGlobal`: global sparse blossom on the detection-event set `D` stops with final state `s`
(`Exec_global(D)`, p. 37). -/
def GlobalFinal (ρ : EvKey V → ℕ) (D : Set V) (s : SBState V) : Prop :=
  W.finalState ρ (fresh D) = some s

/-! ### Regions, mono-edges and SB clusters (Definitions S17, S18) -/

/-- `m` is a mono-edge of the graph: `{a, b}` is an edge and `i + 1 ≤ w({a, b})`. -/
def IsMono (m : MonoEdge V) : Prop := W.G.Adj m.a m.b ∧ (m.i : ℝ) + 1 ≤ W.w s(m.a, m.b)

/-- The region of radius `r` around the detector `u` has traversed the mono-edge `m` from one of
its ends. -/
def MonoCovered (u : V) (r : ℕ) (m : MonoEdge V) : Prop :=
  W.vdist u m.a + ((m.i + 1 : ℕ) : ℝ≥0∞) ≤ (r : ℝ≥0∞) ∨
    W.vdist u m.b + ENNReal.ofReal (W.w s(m.a, m.b) - m.i) ≤ (r : ℝ≥0∞)

/-- The element `x` (vertex or mono-edge) lies in the region of the detector `u` in state `s`. -/
def RegionElt (s : SBState V) (u : V) (x : Elt V) : Prop :=
  u ∈ dets s ∧
    ((∃ y, x = Sum.inl y ∧ W.vdist u y ≤ ((coverOf s u : ℕ) : ℝ≥0∞)) ∨
      (∃ m, x = Sum.inr m ∧ W.IsMono m ∧ W.MonoCovered u (coverOf s u) m))

/-- A collision event between the regions of `u` and `v` was processed at some time `≤ t`. -/
def CollidedBy (ρ : EvKey V → ℕ) (s0 : SBState V) (t : ℕ) (u v : V) : Prop :=
  ∃ s ev, W.run ρ s0 t = some (s, ev) ∧ ∃ l ∈ ev, EvKey.coll u v ∈ l

/-- Detectors `u, v` of the run belong to the same SB cluster at time `t` (Definition S18):
the clusters start as singletons and merge at collision events. -/
def SameSB (ρ : EvKey V → ℕ) (s0 : SBState V) (t : ℕ) (u v : V) : Prop :=
  u ∈ dets s0 ∧ v ∈ dets s0 ∧ Relation.EqvGen (W.CollidedBy ρ s0 t) u v

/-- The elements of the SB cluster of the detector `u` at time `t`: its active detectors and the
vertices and mono-edges explored (highlighted) by their regions at times `≤ t`. -/
def sbElts (ρ : EvKey V → ℕ) (s0 : SBState V) (t : ℕ) (u : V) : Set (Elt V) :=
  {x | ∃ v, W.SameSB ρ s0 t u v ∧
    (x = Sum.inl v ∨ ∃ t' ≤ t, ∃ s, W.stateAt ρ s0 t' = some s ∧ W.RegionElt s v x)}

/-- The SB cluster of `u` is valid at time `t`: none of its active detectors lies in an
unresolved alternating tree (all its regions are frozen). -/
def SBValid (ρ : EvKey V → ℕ) (s0 : SBState V) (t : ℕ) (u : V) : Prop :=
  ∃ s, W.stateAt ρ s0 t = some s ∧
    ∀ v T, W.SameSB ρ s0 t u v → topOf s v = some T → T.IsMatched

/-- The tree of the top-level node containing `v` at time `t` lies in the SB cluster of `u`. -/
def TreeInSB (ρ : EvKey V → ℕ) (s0 : SBState V) (t : ℕ) (u v : V) : Prop :=
  ∃ s T, W.stateAt ρ s0 t = some s ∧ topOf s v = some T ∧
    ∀ X ∈ s, (X.IsOuter ∨ X.IsInner) → rootOf s X = rootOf s T →
      ∀ x, Node.Mem x X.node → W.SameSB ρ s0 t u x

end WGraph

end ParSparseBlossom


