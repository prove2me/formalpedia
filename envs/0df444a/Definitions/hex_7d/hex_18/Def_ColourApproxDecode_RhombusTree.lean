-- Prove2me | Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree
-- name    : ColourApproxDecode_RhombusTree
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:53:53.305614+00:00
-- url     : https://prove2.me/theorems/7d180c13-4f9b-50ed-b69f-b4f98895e306
-- title:
--   Tiles, the rhombus-tree, boundary errors, portal tiles, portal and forbidden errors, portal respecting sets and the cost of fixing an error
-- statement:
--   With $L=2^\ell$: the **syndrome box** is the $L\times L$ rhombus at the origin (nodes $\{0,\dots,L-1\}^2$); $R_0$ is the $2L\times2L$ rhombus based at an **offset** $o\in[-L]\times[-L]$, $[-L]=\{-1,\dots,-L\}$ (p. 4). The **rhombus-tree** splits $R_0$ into four quarters repeatedly down to the $4\times4$ **tiles**; rhombuses are half-open node blocks named by their bottom-left node. A rhombus of side $L/2^i$ is at **level** $i$ ($R_0$ at level $-1$, tiles at level $\ell-2$); the Lean indexes rhombuses by depth $n=i+1$.
--
--   A **level-$i$ boundary error** has two nodes in distinct level-$i$ rhombuses (nodes outside $R_0$ are in no rhombus). **Portal tiles** (the Definition, p. 6): for a rhombus with $2^\kappa$ tiles per side, all boundary tiles if $2^\kappa\le M$; otherwise the four corner tiles and the side tiles whose number along the side (from $0$ at the bottom-left end) is divisible by $2^\kappa/M$. A level-$i$ **portal error** is a level-$i$ boundary error all of whose nodes in $R_0$ lie in level-$i$ portal tiles (nodes outside $R_0$ lie in no rhombus and are unconstrained, the boundary convention of the paper's remarks on pp. 5 and 9); other level-$i$ boundary errors are **forbidden**; a set is **$M$-portal respecting** if no error of it is forbidden at a level $0,\dots,\ell-2$ ($M$ a power of two).
--
--   The **cost of fixing** an error $x$ (p. 9) is $11L/(3\cdot2^iM)$ if $x$ is forbidden at some level, with $i$ the least level at which $x$ is a boundary error, and $0$ otherwise. The helper `InSideTile` (Lemma 8) says that a node lies in a tile of a given rhombus adjacent to a given side.
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Section 2 (pp. 4-5), Section 3 and the Definition (p. 6), Section 5 (p. 9)

import Mathlib
import Definitions.hex_3d.hex_b8.Def_ColourApproxDecode_Lattice

set_option autoImplicit false

/-!
# Tiles, the rhombus-tree, boundary errors, portals and the cost of fixing an error

Mark Walters, *Approximately Decoding the Colour Code*, arXiv:2606.18035v1, Section 2 (pp. 4-5),
Section 3 (the Definition, p. 6) and Section 5 (p. 9).

**Formalization Note.**
* `L = 2^ℓ` (p. 4; all logarithms base 2). The syndrome box is the `L × L` rhombus based at the
  origin, the node block `{0, …, L-1}²`. The rhombus `R₀` has side `2L` and is based at its
  offset `o ∈ [-L] × [-L]`, `[-L] = {-1, …, -L}` (`offsets ℓ`); `R₀` is the node block
  `[o₁, o₁ + 2L) × [o₂, o₂ + 2L)`.
* Rhombuses are half-open node blocks named by their bottom-left node (p. 4). The rhombus-tree
  splits `R₀` into four quarters repeatedly down to the `4 × 4` tiles. A rhombus is indexed here by
  its **depth** `n` (`R₀` has depth `0`) and its position `(a, b) ∈ [0, 2^n)²`; its side is
  `2^(ℓ+1-n)`. The paper's **level** is `i = n - 1`: a rhombus of level `i` has side `L / 2^i`,
  `R₀` is at level `-1` and the tiles are at level `ℓ - 2` (depth `ℓ - 1`). Statements about a
  level `i ≥ 0` use `i : ℕ` and depth `i + 1`.
* Tiles: the tile of a node `p` has index `((p₁ - o₁) / 4, (p₂ - o₂) / 4)` (floor division), the
  tiling of the whole plane by `4 × 4` rhombuses aligned with `R₀`.
* A level-`i` boundary error has two nodes in distinct level-`i` rhombuses (p. 5); nodes outside
  `R₀` belong to no rhombus of the tree.
* Portal tiles (the Definition, p. 6): a rhombus with `2^κ` tiles per side; if `2^κ ≤ M` every
  boundary tile is a portal tile; otherwise the tiles along a side are numbered `0, …, 2^κ - 1`
  from the bottom-left end of the side and the portal tiles are those whose number is divisible by
  `2^κ / M`, together with the four corner tiles. A level-`i` portal error is a level-`i` boundary
  error all of whose nodes lie in level-`i` portal tiles (portal tiles of the level-`i` rhombus
  containing them); every other level-`i` boundary error is level-`i` forbidden. Nodes outside `R₀`
  are in no rhombus and are not constrained: an error crossing `R₀`'s outer boundary is judged by its
  nodes in `R₀` (boundary convention, from the paper's remarks on p. 5 and p. 9; with the literal
  reading such an error would be forbidden for every `M`, and Lemma 10's bound, below `1` for large
  `M`, would fail). A set is `M`-portal respecting if it has no forbidden error at any level
  `0, …, ℓ - 2`. `M` is a power of two (`IsPow2 M`, so `M ≥ 1`).
* The cost of fixing an error (p. 9) is `11L / (3 · 2^i · M)` (real division) where `i` is the
  least level at which it is a boundary error, if it is forbidden at some level, and `0` otherwise.
  (The paper writes "minimum forbidden level"; Lemma 10 uses the minimum boundary level, and the
  two coincide by Lemma 5.)
-/

noncomputable section

namespace ColourApproxDecode

open Finset

/-- `M` is a power of two (in particular `M ≥ 1`). -/
def IsPow2 (M : ℕ) : Prop := ∃ m : ℕ, M = 2 ^ m

/-- The syndrome box: the `L × L` rhombus based at the origin, the nodes `{0, …, L-1}²`. -/
def syndromeBox (L : ℕ) : Finset Node := (Ico (0 : ℤ) L) ×ˢ (Ico (0 : ℤ) L)

/-- The possible offsets of `R₀`: `[-L] × [-L]` with `[-L] = {-1, -2, …, -L}`, `L = 2^ℓ`. -/
def offsets (ℓ : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(2 ^ ℓ : ℤ)) (-1)) ×ˢ (Icc (-(2 ^ ℓ : ℤ)) (-1))

/-- The node `p` lies in `R₀`, the `2L × 2L` rhombus based at the offset `o` (`L = 2^ℓ`). -/
def InR0 (ℓ : ℕ) (o : ℤ × ℤ) (p : Node) : Prop :=
  o.1 ≤ p.1 ∧ p.1 < o.1 + 2 * 2 ^ ℓ ∧ o.2 ≤ p.2 ∧ p.2 < o.2 + 2 * 2 ^ ℓ

instance (ℓ : ℕ) (o : ℤ × ℤ) (p : Node) : Decidable (InR0 ℓ o p) := by
  unfold InR0; infer_instance

/-- Position `(a, b)` of the depth-`n` rhombus of the tree containing `p ∈ R₀`
(side `2^(ℓ+1-n)`, level `n - 1`). -/
def rhombusIdx (ℓ : ℕ) (o : ℤ × ℤ) (n : ℕ) (p : Node) : ℤ × ℤ :=
  ((p.1 - o.1) / (2 ^ (ℓ + 1 - n) : ℤ), (p.2 - o.2) / (2 ^ (ℓ + 1 - n) : ℤ))

/-- The nodes of the depth-`n` rhombus at position `(a, b)`: the half-open block of side
`s = 2^(ℓ+1-n)` based at `o + s · (a, b)`. -/
def rhombusNodes (ℓ : ℕ) (o : ℤ × ℤ) (n : ℕ) (a b : ℤ) : Finset Node :=
  (Ico (o.1 + a * 2 ^ (ℓ + 1 - n)) (o.1 + (a + 1) * 2 ^ (ℓ + 1 - n))) ×ˢ
    (Ico (o.2 + b * 2 ^ (ℓ + 1 - n)) (o.2 + (b + 1) * 2 ^ (ℓ + 1 - n)))

/-- The rhombus-tree (p. 5): all rhombuses of depth `0, …, ℓ - 1` (levels `-1, …, ℓ - 2`), from
`R₀` down to the tiles, each as its set of nodes. -/
def rhombusTree (ℓ : ℕ) (o : ℤ × ℤ) : Finset (Finset Node) :=
  (range ℓ).biUnion (fun n =>
    ((Ico (0 : ℤ) (2 ^ n)) ×ˢ (Ico (0 : ℤ) (2 ^ n))).image
      (fun ab => rhombusNodes ℓ o n ab.1 ab.2))

/-- The index of the tile (`4 × 4` rhombus of the tiling aligned with `R₀`) containing `p`. -/
def tileIdx (o : ℤ × ℤ) (p : Node) : ℤ × ℤ := ((p.1 - o.1) / 4, (p.2 - o.2) / 4)

/-- The six faces containing the node `p`. -/
def starTris (p : Node) : Finset Tri :=
  {(false, p), (false, (p.1 - 1, p.2)), (false, (p.1, p.2 - 1)),
   (true, (p.1 - 1, p.2)), (true, (p.1, p.2 - 1)), (true, (p.1 - 1, p.2 - 1))}

/-- The faces having a node in the node set `R`. -/
def trisMeeting (R : Finset Node) : Finset Tri := R.biUnion starTris

/-- `t` is a boundary error at depth `n` (level `n - 1`): it has two nodes of `R₀` lying in
distinct depth-`n` rhombuses. There are none at depth `0`. -/
def IsBoundaryAtDepth (ℓ : ℕ) (o : ℤ × ℤ) (n : ℕ) (t : Tri) : Prop :=
  ∃ p ∈ verts t, ∃ q ∈ verts t, InR0 ℓ o p ∧ InR0 ℓ o q ∧ rhombusIdx ℓ o n p ≠ rhombusIdx ℓ o n q

/-- `t` is a level-`i` boundary error (`i ≥ 0`, p. 5): it contains nodes in two distinct level-`i`
rhombuses. -/
def IsBoundaryErr (ℓ : ℕ) (o : ℤ × ℤ) (i : ℕ) (t : Tri) : Prop :=
  IsBoundaryAtDepth ℓ o (i + 1) t

/-- The Definition (p. 6). The tile with index `(A, B)` (relative to `R₀`) is a portal tile of the
depth-`n` rhombus containing it. That rhombus has `K = 2^(ℓ-1-n)` tiles per side and the tile has
position `(a, b) = (A mod K, B mod K)` inside it. It is a boundary tile if `a` or `b` is `0` or
`K - 1`. If `K ≤ M` every boundary tile is a portal tile; otherwise a portal tile is a corner tile
or a tile on a side whose number along that side (`b` on the diagonal sides `a = 0`, `a = K - 1`;
`a` on the horizontal sides `b = 0`, `b = K - 1`; counted from the bottom-left end) is divisible by
`K / M`. -/
def IsPortalTile (ℓ M n : ℕ) (A B : ℤ) : Prop :=
  (A % (2 ^ (ℓ - 1 - n) : ℤ) = 0 ∨ A % (2 ^ (ℓ - 1 - n) : ℤ) = 2 ^ (ℓ - 1 - n) - 1 ∨
    B % (2 ^ (ℓ - 1 - n) : ℤ) = 0 ∨ B % (2 ^ (ℓ - 1 - n) : ℤ) = 2 ^ (ℓ - 1 - n) - 1) ∧
  ((2 ^ (ℓ - 1 - n) : ℤ) ≤ M ∨
    ((A % (2 ^ (ℓ - 1 - n) : ℤ) = 0 ∨ A % (2 ^ (ℓ - 1 - n) : ℤ) = 2 ^ (ℓ - 1 - n) - 1) ∧
      (B % (2 ^ (ℓ - 1 - n) : ℤ) = 0 ∨ B % (2 ^ (ℓ - 1 - n) : ℤ) = 2 ^ (ℓ - 1 - n) - 1)) ∨
    ((A % (2 ^ (ℓ - 1 - n) : ℤ) = 0 ∨ A % (2 ^ (ℓ - 1 - n) : ℤ) = 2 ^ (ℓ - 1 - n) - 1) ∧
      ((2 ^ (ℓ - 1 - n) : ℤ) / M) ∣ B % (2 ^ (ℓ - 1 - n) : ℤ)) ∨
    ((B % (2 ^ (ℓ - 1 - n) : ℤ) = 0 ∨ B % (2 ^ (ℓ - 1 - n) : ℤ) = 2 ^ (ℓ - 1 - n) - 1) ∧
      ((2 ^ (ℓ - 1 - n) : ℤ) / M) ∣ A % (2 ^ (ℓ - 1 - n) : ℤ)))

/-- The node `p` lies in `R₀` and in a portal tile of the depth-`n` rhombus containing it. -/
def InPortalTile (ℓ : ℕ) (o : ℤ × ℤ) (M n : ℕ) (p : Node) : Prop :=
  InR0 ℓ o p ∧ IsPortalTile ℓ M n (tileIdx o p).1 (tileIdx o p).2

/-- A level-`i` portal error (p. 5): a level-`i` boundary error all of whose nodes in `R₀` lie in
level-`i` portal tiles. A node outside `R₀` lies in no rhombus of the tree and is not constrained
(boundary convention: the paper's remarks on p. 5, "all boundary errors are portal errors" when a
rhombus has at most `M` tiles per side, and p. 9, a rhombus with a forbidden error has `M + 1`
portal tiles per side, exclude errors made forbidden only by a node outside `R₀`). -/
def IsPortalErr (ℓ : ℕ) (o : ℤ × ℤ) (M i : ℕ) (t : Tri) : Prop :=
  IsBoundaryErr ℓ o i t ∧ ∀ p ∈ verts t, InR0 ℓ o p → InPortalTile ℓ o M (i + 1) p

/-- A level-`i` forbidden error (p. 5): a level-`i` boundary error that is not a level-`i` portal
error (some node of it in `R₀` lies outside the level-`i` portal tiles). -/
def IsForbidden (ℓ : ℕ) (o : ℤ × ℤ) (M i : ℕ) (t : Tri) : Prop :=
  IsBoundaryErr ℓ o i t ∧ ¬ ∀ p ∈ verts t, InR0 ℓ o p → InPortalTile ℓ o M (i + 1) p

/-- `E` is `M`-portal respecting for the offset `o` (p. 5): no error of `E` is forbidden at any
level `0, …, ℓ - 2`. -/
def IsPortalRespecting (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) (E : Finset Tri) : Prop :=
  ∀ t ∈ E, ∀ i : ℕ, i + 2 ≤ ℓ → ¬ IsForbidden ℓ o M i t

/-- The node `p` lies in the depth-`n` rhombus at position `(a, b)` of the tree, in one of its
tiles adjacent to the side `s` (`0` bottom, `1` top, `2` left diagonal, `3` right diagonal). The
rhombus has `K = 2^(ℓ-1-n)` tiles per side, its tiles have indices `[aK, aK + K) × [bK, bK + K)`. -/
def InSideTile (ℓ : ℕ) (o : ℤ × ℤ) (n : ℕ) (a b : ℤ) (s : Fin 4) (p : Node) : Prop :=
  InR0 ℓ o p ∧ rhombusIdx ℓ o n p = (a, b) ∧
    match s with
    | 0 => (tileIdx o p).2 = b * 2 ^ (ℓ - 1 - n)
    | 1 => (tileIdx o p).2 = b * 2 ^ (ℓ - 1 - n) + 2 ^ (ℓ - 1 - n) - 1
    | 2 => (tileIdx o p).1 = a * 2 ^ (ℓ - 1 - n)
    | 3 => (tileIdx o p).1 = a * 2 ^ (ℓ - 1 - n) + 2 ^ (ℓ - 1 - n) - 1

open Classical in
/-- The cost of fixing the error `x` (p. 9): `11L / (3 · 2^i · M)` if `x` is forbidden at some level
`0, …, ℓ - 2`, where `i` is the least level at which `x` is a boundary error; `0` otherwise. -/
noncomputable def fixCost (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) (x : Tri) : ℝ :=
  if h : ∃ j : ℕ, j + 2 ≤ ℓ ∧ IsForbidden ℓ o M j x then
    11 * (2 : ℝ) ^ ℓ /
      (3 * (2 : ℝ) ^ (Nat.find (p := fun i => IsBoundaryErr ℓ o i x)
        ⟨h.choose, h.choose_spec.2.1⟩) * M)
  else 0

end ColourApproxDecode

end


