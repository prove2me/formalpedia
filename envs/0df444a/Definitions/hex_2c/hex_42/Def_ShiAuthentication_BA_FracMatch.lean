-- Prove2me | Definitions.hex_2c.hex_42.Def_ShiAuthentication_BA_FracMatch
-- name    : ShiAuthentication_BA_FracMatch
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:26:21.460504+00:00
-- url     : https://prove2.me/theorems/2c42e09f-0b88-585e-9cd3-1ec245fec505
-- title:
--   A polynomial-time matching functional between $\nu$ and $\tau$ (fractional matching via the bipartite double cover)
-- statement:
--   A concrete, polynomial-time computable functional $\mathrm{fracMM}$ on finite edge sets $E\subseteq\mathbb N\times\mathbb N$ with
--
--   $$
--   \nu(E)\;\le\;\mathrm{fracMM}(E)\;\le\;\tau(E),
--   $$
--
--   where $\nu$ is the matching number and $\tau$ the vertex-cover number. Let $L$ be the set of loop vertices $\{a:(a,a)\in E\}$ and let $E'$ be the edges of $E$ avoiding $L$. Let $B$ be the bipartite double cover of $E'$: left and right copies of the vertices, with $a_L b_R$ and $b_L a_R$ for every edge $\{a,b\}\in E'$. Then
--
--   $$
--   \mathrm{fracMM}(E)=\Big\lceil \tfrac{\nu(B)}{2}\Big\rceil+|L|,
--   $$
--
--   where $\nu(B)$ is computed by the augmenting-path algorithm (breadth-first search over alternating paths, which are stored explicitly; at most $|V|$ augmentations). The quantity $\nu(B)/2$ is the fractional matching number of $E'$.
--
--   In the output rule of $\Pi_{\mathrm{Confirm}}$ (Protocol 1 of the source), $\mathrm{fracMM}$ can replace the maximum matching size $\nu$. The correctness proof uses only $\nu\le\mathrm{mm}\le\tau$, and general maximum matching (Edmonds' blossom algorithm) is then not needed for polynomial local computation.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, Protocol 1 (p. 19) and proof of Theorem 4.6 (p. 22, 'finding a maximum matching require polynomial computation'); replacement of nu by the fractional matching number

import Definitions.hex_15.hex_28.Def_ShiAuthentication_BA_Generic

set_option autoImplicit false

namespace ShiAuthentication.BA.FracMatch

/-! # A computable matching functional between `ν` and `τ`

Bipartite matching by augmenting paths (breadth-first search storing explicit alternating
paths), applied to the bipartite double cover of the loop-free core of an edge set. The value
`fracMM E` is `⌈ν(B)/2⌉ + |loop vertices|`, where `B` is the double cover of the edges of `E`
avoiding loop vertices. It lies between the matching number and the vertex-cover number of `E`. -/

/-- A bipartite matching is a list of pairs `(left, right)`. The left vertex matched to `r`. -/
def mateR (M : List (ℕ × ℕ)) (r : ℕ) : Option ℕ :=
  (M.find? (fun p => p.2 == r)).map Prod.fst

/-- Left vertices from which the search continues, each with the alternating path (its list of
non-matching edges `(l, r)`) by which it was reached: the free left vertices of `V` (empty path)
and the partners of the reached right vertices. -/
def actives (V : List ℕ) (M : List (ℕ × ℕ)) (reach : List (ℕ × List (ℕ × ℕ))) :
    List (ℕ × List (ℕ × ℕ)) :=
  (V.filter (fun l => !(M.any (fun p => p.1 == l)))).map (fun l => (l, [])) ++
    reach.filterMap (fun q => (mateR M q.1).map (fun l => (l, q.2)))

/-- One breadth-first round: every edge from an active left vertex to a not yet reached right
vertex `r ∈ V` reaches `r`, recording the extended path. -/
def bfsStep (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ))
    (reach : List (ℕ × List (ℕ × ℕ))) : List (ℕ × List (ℕ × ℕ)) :=
  (actives V M reach).foldl (fun acc a =>
    V.foldl (fun acc' r =>
      if adj a.1 r && !(acc'.any (fun q => q.1 == r)) then acc' ++ [(r, a.2 ++ [(a.1, r)])]
      else acc') acc) reach

/-- The alternating search, run to saturation (`|V| + 1` rounds suffice). -/
def bfs (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ)) : List (ℕ × List (ℕ × ℕ)) :=
  (bfsStep V adj M)^[V.length + 1] []

/-- Augment `M` along the path whose non-matching edges are `P`. -/
def augment (M P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  M.filter (fun e => !(P.any (fun p => p.2 == e.2))) ++ P

/-- One augmentation, if a free right vertex is reachable. -/
def augStep (V : List ℕ) (adj : ℕ → ℕ → Bool) (M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match (bfs V adj M).find? (fun q => (mateR M q.1).isNone) with
  | some q => augment M q.2
  | none => M

/-- A maximum matching of the bipartite graph with left and right vertex list `V` and edges
`{(l, r) : adj l r}` (`|V|` augmentations suffice). -/
def bipMatch (V : List ℕ) (adj : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (augStep V adj)^[V.length] []

/-- The matching number of that bipartite graph. -/
def bipNu (V : List ℕ) (adj : ℕ → ℕ → Bool) : ℕ := (bipMatch V adj).length

/-- Vertices carrying a loop `(a, a)`. -/
def loopVs (E : Finset (ℕ × ℕ)) : Finset ℕ :=
  (E.filter (fun e => e.1 = e.2)).image Prod.fst

/-- Loop-free edges avoiding all loop vertices. -/
def coreE (E : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  E.filter (fun e => e.1 ≠ e.2 ∧ e.1 ∉ loopVs E ∧ e.2 ∉ loopVs E)

/-- The sorted list of endpoints. -/
def vertsOf (F : Finset (ℕ × ℕ)) : List ℕ :=
  (F.image Prod.fst ∪ F.image Prod.snd).sort (· ≤ ·)

/-- `fracMM E = ⌈ν(B)/2⌉ + |loopVs E|`, `B` the bipartite double cover of `coreE E`. -/
def fracMM (E : Finset (ℕ × ℕ)) : ℕ :=
  (bipNu (vertsOf (coreE E)) (fun a b => decide ((a, b) ∈ coreE E ∨ (b, a) ∈ coreE E)) + 1) / 2 +
    (loopVs E).card

end ShiAuthentication.BA.FracMatch


