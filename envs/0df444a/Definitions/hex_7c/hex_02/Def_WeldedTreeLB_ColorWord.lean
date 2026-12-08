-- Prove2me | Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
-- name    : WeldedTreeLB_ColorWord
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:36.780703+00:00
-- url     : https://prove2.me/theorems/7c02105e-5e52-5e61-b0b4-695b38bec7b0
-- title:
--   Color words, minimal partial trees, block violations, color-word states |A,B⟩, cores, H_{≤t}, clipped states (70), and the recorded-path projector Γ
-- statement:
--   Sections 3.3-3.4.
--
--   - Color words (Definition 3.7): $c_i\ne c_{i+1}$, $c_0\ne b$. Walks in a partial welded tree; a pair $(A,B)$ of label sets (left- and right-rooted color words with labels, injective and jointly injective).
--   - Consistency (Definition 3.9), minimality (Definition 3.11: removing one input-output pair breaks consistency), blocks (Definition 3.10: the depth-$n/2$ subtrees), block visits, collisions (two visits of one block with different rooted prefixes) and overflows (exit from a block root to its parent) (Definition 3.12).
--   - $M(A,B)$, the weights $\omega(P,W)=1/(M)_{|P|}\prod_c1/(K_c)_{|W_c|}$ (72), and $|A,B\rangle=\sum_{M(A,B)}\sqrt{w}|P,W\rangle$ with $w=\omega/\sum\omega$ (65)-(66), $0$ if $M(A,B)=\emptyset$.
--   - The core size $|(A,B)|$ (Definition 3.14, (68)): for each length-$n/2$ prefix $p$, the vertices of $\mathrm{cl}(A_p)$ at depth at least $|a_p|=\min\{|g_p|,n\}$; summed over both sides.
--   - $H_{\le t}$ and $\Pi_{\le t}$ (Definition 3.15); the extension of $(A,B)$ by a query $(x,c)$, $M(A,B)|^{x,c}$, the clipped states (70) and $\Pi_{\le t}|^{x,c}$.
--   - Recorded paths and $\Gamma$ (p. 26).
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Definitions 3.7-3.15, eqs. (65)-(72), pp. 15-18; proof of Theorem 4.3, p. 26

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle

/-!
# Color words, color-word states, cores and the color-word subspaces

Section 3.3 (Definitions 3.6–3.15, eqs. (65)–(69), pp. 15–17), the clipped states (70) of
Section 3.4 (p. 18), the weights (72), and the recorded-path projector `Γ` of the proof of
Theorem 4.3 (p. 26) of arXiv:2609.26712v1.
-/

namespace WeldedTreeLB

open scoped ComplexConjugate

variable {n : ℕ}

/-- A color word (Definition 3.7, p. 16): a string `(c_0, …, c_{t-1})` over `{r, g, b}` with
`c_i ≠ c_{i+1}` and `c_0 ≠ b`. -/
def IsColorWord (w : List Color) : Prop :=
  w.IsChain (fun c c' => c ≠ c') ∧ w.head? ≠ some Color.b

/-- The walk in the partial welded tree `T_{P,W}` from `v` following the colors of `w` in order:
the list of visited vertices `v_0 = v, v_1, …, v_{|w|}`, or `none` if a required edge is missing
(Definition 3.9, p. 16). -/
def walk (W : WeldDb n) : Vert n → List Color → Option (List (Vert n))
  | v, [] => some [v]
  | v, c :: w => (nbr W c v).bind fun u => (walk W u w).map fun vs => v :: vs

/-- The vertex reached from `v` by following `w`. -/
def walkEnd (W : WeldDb n) (v : Vert n) (w : List Color) : Option (Vert n) :=
  (walk W v w).bind List.getLast?

/-- A pair `(A, B)` of label sets (p. 16): color-word sets `A` (rooted at the left root `0̲_0`)
and `B` (rooted at the right root `0̄_0`) with label functions `ℓ_A`, `ℓ_B` (only their values on
`A`, `B` matter). -/
structure Desc (n : ℕ) where
  /-- Words rooted at the left root. -/
  A : Finset (List Color)
  /-- Words rooted at the right root. -/
  B : Finset (List Color)
  /-- Labels of the words of `A`. -/
  lA : List Color → Lbl n
  /-- Labels of the words of `B`. -/
  lB : List Color → Lbl n

/-- Well-formedness (p. 16): all words are color words, `ℓ_A` and `ℓ_B` are injective, and
`Im(ℓ_A) ∩ Im(ℓ_B) = ∅`. -/
def Desc.WF (d : Desc n) : Prop :=
  (∀ w ∈ d.A, IsColorWord w) ∧ (∀ w ∈ d.B, IsColorWord w) ∧ Set.InjOn d.lA d.A ∧
    Set.InjOn d.lB d.B ∧ ∀ w ∈ d.A, ∀ v ∈ d.B, d.lA w ≠ d.lB v

/-- The rooted words `(ρ, w)`: `ρ = false` for `w ∈ A` (left root), `ρ = true` for `w ∈ B`. -/
def Desc.rooted (d : Desc n) : Finset (Bool × List Color) :=
  d.A.image (fun w => (false, w)) ∪ d.B.image (fun w => (true, w))

/-- The label of a rooted word. -/
def Desc.lab (d : Desc n) (p : Bool × List Color) : Lbl n :=
  if p.1 then d.lB p.2 else d.lA p.2

/-- `T_{P,W}` is left-consistent with `A` and right-consistent with `B` (Definition 3.9): following
each word from its root reaches a vertex labeled by the word's label. -/
def Consistent (D : WDb n) (d : Desc n) : Prop :=
  ∀ p ∈ d.rooted, ∃ u, walkEnd D.2 (root n p.1) p.2 = some u ∧ D.1 u = some (d.lab p)

/-- `D'` is obtained from `D` by deleting entries: every input–output pair of `P'` and of each
`W'_c` is one of `D`. -/
def SubDb (D' D : WDb n) : Prop :=
  (∀ v y, D'.1 v = some y → D.1 v = some y) ∧ ∀ c a a', D'.2 c a = some a' → D.2 c a = some a'

/-- The number of input–output pairs of a database, `|P| + ∑_c |W_c|`. -/
noncomputable def totalSize (D : WDb n) : ℕ := dbSize D.1 + ∑ c, dbSize (D.2 c)

/-- Minimality (Definition 3.11, p. 16): consistent with `(A, B)`, and removing a single
input–output pair from `P` or from some `W_c` breaks consistency. -/
def Minimal (D : WDb n) (d : Desc n) : Prop :=
  Consistent D d ∧ ∀ D', SubDb D' D → totalSize D' + 1 = totalSize D → ¬ Consistent D' d

/-- The block containing a vertex (Definition 3.10, p. 16): a vertex of depth at least `n/2` lies
in the block of its depth-`n/2` ancestor (side, index); vertices above the blocks lie in none. -/
def blockOf (v : Vert n) : Option (Bool × ℕ) :=
  if n / 2 ≤ v.depth then some (v.side, v.idx / 2 ^ (v.depth - n / 2)) else none

/-- Position `i` of a vertex sequence starts a block visit: the vertex lies in a block, and the
previous vertex (if any) lies in a different block or in none. A continuous stay in a block is
one visit (p. 16). -/
def IsVisit (vs : List (Vert n)) (i : ℕ) : Prop :=
  ∃ v, vs[i]? = some v ∧ blockOf v ≠ none ∧
    (i = 0 ∨ ∃ u, vs[i - 1]? = some u ∧ blockOf u ≠ blockOf v)

/-- A block collision (p. 16): two block visits, possibly along the same rooted word, in the same
block, whose rooted prefixes `(ρ^w, p^w_i)`, `(ρ^v, p^v_j)` differ. The prefix of a visit at
position `i` is the first `i` letters of the word. -/
def Collision (D : WDb n) (d : Desc n) : Prop :=
  ∃ p ∈ d.rooted, ∃ p' ∈ d.rooted, ∃ vs vs' i j v v',
    walk D.2 (root n p.1) p.2 = some vs ∧ walk D.2 (root n p'.1) p'.2 = some vs' ∧
    IsVisit vs i ∧ IsVisit vs' j ∧ vs[i]? = some v ∧ vs'[j]? = some v' ∧
    blockOf v = blockOf v' ∧ (p.1, p.2.take i) ≠ (p'.1, p'.2.take j)

/-- A block overflow (p. 16): some word's path exits a block through a non-weld edge, i.e. steps
from a block root (depth `n/2`) to its parent. -/
def Overflow (D : WDb n) (d : Desc n) : Prop :=
  ∃ p ∈ d.rooted, ∃ vs i u u', walk D.2 (root n p.1) p.2 = some vs ∧ vs[i]? = some u ∧
    vs[i + 1]? = some u' ∧ u.depth = n / 2 ∧ u'.depth + 1 = n / 2

open Classical in
/-- `M(A, B)`: the minimal trees for `(A, B)` with no block violation (Definition 3.12, p. 17). -/
noncomputable def Mset (d : Desc n) : Finset (WDb n) :=
  Finset.univ.filter fun D => Minimal D d ∧ ¬ Collision D d ∧ ¬ Overflow D d

/-- The weight `ω(P, W) = 1/(M)_{|P|} ∏_c 1/(K_c)_{|W_c|}` (eq. (72), p. 18): the probability that a
uniform injection and independent uniform matchings agree with `(P, W)` on its domain (eq. (65)). -/
noncomputable def omega (D : WDb n) : ℝ :=
  ((Nat.descFactorial (bigM n) (dbSize D.1) : ℝ))⁻¹ *
    ∏ c : Color, ((Nat.descFactorial (Kc n c) (dbSize (D.2 c)) : ℝ))⁻¹

/-- The normalization `∑_{D ∈ M(A,B)} ω(D)`. -/
noncomputable def Zw (d : Desc n) : ℝ := ∑ D ∈ Mset d, omega D

/-- The color-word state `|A, B⟩ = ∑_{(P,W) ∈ M(A,B)} √w(P,W) |P, W⟩`, `w = ω / ∑ ω` (eqs. (65),
(66), p. 17); it is `0` when `M(A, B) = ∅`. -/
noncomputable def ketAB (d : Desc n) : Hil (WDb n) :=
  ∑ D ∈ Mset d, ((Real.sqrt (omega D / Zw d) : ℝ) : ℂ) • ket D

/-! ### Cores and sizes (Definition 3.14, eq. (68)) -/

open Classical in
/-- The indexing prefixes `p` of length `n/2` of the words of a side (p. 17). -/
noncomputable def blockPrefixes (n : ℕ) (S : Finset (List Color)) : Finset (List Color) :=
  (S.filter fun w => n / 2 ≤ w.length).image fun w => w.take (n / 2)

open Classical in
/-- `A_p`: the words of a side whose prefix of length `n/2` is `p` (including `p` itself). -/
noncomputable def groupOf (n : ℕ) (S : Finset (List Color)) (p : List Color) :
    Finset (List Color) :=
  S.filter fun w => n / 2 ≤ w.length ∧ w.take (n / 2) = p

open Classical in
/-- `|a_p| = min{|g_p|, n}`, where `g_p` is the longest common prefix of `A_p`: the largest
`k ≤ n` such that all words of `A_p` have length at least `k` and agree on their first `k`
letters. -/
noncomputable def anchorLen (n : ℕ) (G : Finset (List Color)) : ℕ :=
  ((Finset.range (n + 1)).filter fun k => ∀ w ∈ G, ∀ w' ∈ G, k ≤ w.length ∧ w.take k = w'.take k).sup id

/-- The closure `cl(A_p)`: all prefixes of words of `A_p` (Definition 3.8). -/
noncomputable def closure (G : Finset (List Color)) : Finset (List Color) := by
  classical
  exact G.biUnion fun w => (Finset.range (w.length + 1)).image fun k => w.take k

open Classical in
/-- The number of vertices of the core component `T_p`: the minimal subtree of the prefix tree
`cl(A_p)` containing `a_p` and all marked words consists of the prefixes `u ∈ cl(A_p)` that extend
`a_p`, i.e. with `|u| ≥ |a_p|` (Definition 3.14, p. 17). -/
noncomputable def componentSize (n : ℕ) (S : Finset (List Color)) (p : List Color) : ℕ :=
  ((closure (groupOf n S p)).filter fun u => anchorLen n (groupOf n S p) ≤ u.length).card

/-- The number of core vertices contributed by one side. -/
noncomputable def sideCoreSize (n : ℕ) (S : Finset (List Color)) : ℕ :=
  ∑ p ∈ blockPrefixes n S, componentSize n S p

/-- The size `|(A, B)| := |C(A, B)|`, the number of vertices of the core forest (Definition 3.14,
eq. (68), p. 17). -/
noncomputable def coreSize (d : Desc n) : ℕ := sideCoreSize n d.A + sideCoreSize n d.B

/-- `H_{≤t} = span{|A, B⟩ : |(A, B)| ≤ t}` (Definition 3.15, eq. (69), p. 17). -/
noncomputable def Hle (n t : ℕ) : Submodule ℂ (Hil (WDb n)) :=
  Submodule.span ℂ {v | ∃ d : Desc n, d.WF ∧ coreSize d ≤ t ∧ v = ketAB d}

/-- `Π_{≤t}`, the orthogonal projector onto `H_{≤t}` (Definition 3.15). -/
noncomputable def PiLe (n t : ℕ) : Op (WDb n) := (Hle n t).starProjection

/-! ### Clipping (Section 3.4, p. 18) -/

/-- The word reached by following the `c`-colored edge at the end of `w`: cancel the last letter
if it is `c`, otherwise append `c`; `none` for the missing blue edge at a global root. -/
def extWord (w : List Color) (c : Color) : Option (List Color) :=
  if w = [] ∧ c = Color.b then none
  else if w.getLast? = some c then some w.dropLast else some (w ++ [c])

open Classical in
/-- Add the rooted word `(ρ, w)` with label `s` to a description. -/
noncomputable def Desc.add (d : Desc n) (ρ : Bool) (w : List Color) (s : Lbl n) : Desc n :=
  if ρ then { d with B := insert w d.B, lB := Function.update d.lB w s }
  else { d with A := insert w d.A, lA := Function.update d.lA w s }

/-- The database `D ∈ M(A, B)` admits the extension of `(A, B)` by the query `(x, c)` without a
block violation (p. 18): if no word is labeled `x`, or the requested global-root edge does not
exist, there is no change; if the extended word is already a marked word, it retains its label;
otherwise it receives a fresh label and some extension of `D` (one valid weld partner suffices)
is a violation-free minimal tree for the extended description. -/
def Admits (d : Desc n) (x : Lbl n) (c : Color) (D : WDb n) : Prop :=
  (∀ p ∈ d.rooted, d.lab p ≠ x) ∨
  ∃ p ∈ d.rooted, d.lab p = x ∧
    match extWord p.2 c with
    | none => True
    | some w' =>
      (p.1, w') ∈ d.rooted ∨
      ∃ s : Lbl n, (∀ v, D.1 v ≠ some s) ∧ ∃ D', SubDb D D' ∧ D' ∈ Mset (d.add p.1 w' s)

open Classical in
/-- The clipped state `|(A, B)|^{x,c}⟩ = ∑_{(P,W) ∈ M(A,B)|^{x,c}} √w(P,W) |P, W⟩` with the
original weights, not renormalized (eq. (70), p. 18). -/
noncomputable def clippedKet (d : Desc n) (x : Lbl n) (c : Color) : Hil (WDb n) :=
  ∑ D ∈ (Mset d).filter (fun D => Admits d x c D),
    ((Real.sqrt (omega D / Zw d) : ℝ) : ℂ) • ket D

/-- `Π_{≤t}|^{x,c}`: the projector onto the span of the clipped states with `|(A, B)| ≤ t`
(p. 18). -/
noncomputable def PiLeClip (n t : ℕ) (x : Lbl n) (c : Color) : Op (WDb n) :=
  (Submodule.span ℂ {v | ∃ d : Desc n, d.WF ∧ coreSize d ≤ t ∧ v = clippedKet d x c}).starProjection

/-! ### Recorded paths (proof of Theorem 4.3, p. 26) -/

/-- A database contains a recorded path between the two roots: a vertex sequence from `0̲_0` to
`0̄_0` whose vertices all have labels in `P` and whose consecutive vertices are joined by a tree
edge or by a weld edge occurring in the corresponding `W_c`. -/
def HasRecordedPath (D : WDb n) : Prop :=
  ∃ vs : List (Vert n), vs.head? = some (root n false) ∧ vs.getLast? = some (root n true) ∧
    (∀ v ∈ vs, D.1 v ≠ none) ∧ vs.IsChain fun u v => ∃ c, nbr D.2 c u = some v

open Classical in
/-- `Γ`, the diagonal projector onto databases containing a recorded path between the two roots
(p. 26). -/
noncomputable def Gamma (n : ℕ) : Op (WDb n) := diagProj fun D : WDb n => HasRecordedPath D

end WeldedTreeLB


