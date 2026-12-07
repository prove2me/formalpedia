-- Prove2me | Definitions.hex_44.hex_98.Def_LocalDecodersFT_Layout
-- name    : LocalDecodersFT_Layout
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:43.084482+00:00
-- url     : https://prove2.me/theorems/4498b049-353d-53ce-aafc-2396c93034fb
-- title:
--   The toric-code hierarchy and its two-dimensional layouts (sites, wires, torus metric)
-- statement:
--   For an $L\times L$ torus, a factor $n$ and $K$ slices with $n^K\mid L$, slice $k$ has the sites $r\in\{0,\dots,L/n^k-1\}^2$. Same-slice nearest neighbours are $r$ and $r+\hat x$, $r+\hat y$ (mod $L/n^k$), and the parent of $r$ is $(\lfloor r_x/n\rfloor,\lfloor r_y/n\rfloor)$.
--
--   A **layout** places every site at a point of the Euclidean torus $\mathbb R^2/L\mathbb Z^2$. It realizes every same-slice nearest-neighbour pair and every child-parent pair by a wire, a polygonal path between the two endpoints. The length of a wire is the sum of the Euclidean lengths of its segments. A point lies on a wire if it lies on one of its segments modulo $L\mathbb Z^2$.
--
--   **Formalization Note** Wires are zero-width paths given by lifts to $\mathbb R^2$.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Sections 7.2 and 7.4, pp. 82-83, 91-93

import Mathlib

/-!
The coarse-grained toric-code hierarchy of Section 7.2 and two-dimensional layouts of it
(Selub, Bhardwaj, Lake, arXiv:2609.11457v2, Sections 7.1-7.2 and 7.4, pp. 77-78, 83-84, 91-93).

For an `L × L` torus, a coarse-graining factor `n` and `K` slices with `n^K ∣ L`, slice `k < K`
is `Λ_k = (ℤ/(L/n^k)ℤ)²`; a site is represented by `r = (r_x, r_y)` with `0 ≤ r_x, r_y < L/n^k`.
Same-slice nearest neighbours are `r` and `r + x̂`, `r + ŷ` (mod `L/n^k`); the parent of
`r ∈ Λ_k` (`k ≤ K − 2`) is `π_k(r) = (⌊r_x/n⌋, ⌊r_y/n⌋)` (writing `r = n R + a`,
`a ∈ {0, …, n−1}²`).

A layout places every site at a point of the Euclidean torus `ℝ²/Lℤ²` (given by a lift in `ℝ²`)
and realizes every same-slice nearest-neighbour pair and every child-parent pair by a wire: a
polygonal path in the torus (a list of points of `ℝ²`, consecutive points joined by segments).
-/

namespace LocalDecodersFT

/-- A site of the hierarchy: slice `k` and representative `r`. -/
structure HSite where
  k : ℕ
  r : ℕ × ℕ
  deriving DecidableEq

/-- The site exists: `k < K` and `0 ≤ r_x, r_y < L/n^k`. -/
def HSite.Valid (L n K : ℕ) (x : HSite) : Prop :=
  x.k < K ∧ x.r.1 < L / n ^ x.k ∧ x.r.2 < L / n ^ x.k

/-- The same-slice nearest neighbour of a site in direction `d` (`0`: `+x̂`, `1`: `+ŷ`). -/
def HSite.nbr (L n : ℕ) (x : HSite) (d : Fin 2) : HSite :=
  if d = 0 then ⟨x.k, ((x.r.1 + 1) % (L / n ^ x.k), x.r.2)⟩
  else ⟨x.k, (x.r.1, (x.r.2 + 1) % (L / n ^ x.k))⟩

/-- The parent `π_k(r) ∈ Λ_{k+1}` of a site of slice `k`. -/
def HSite.parent (n : ℕ) (x : HSite) : HSite := ⟨x.k + 1, (x.r.1 / n, x.r.2 / n)⟩

/-- The wires of the hierarchy: same-slice nearest-neighbour wires `(x, d)` for valid `x`, and
promotion wires from a valid site `x` of slice `k ≤ K − 2` to its parent. -/
inductive WireId
  | nn (x : HSite) (d : Fin 2)
  | up (x : HSite)

/-- The wire exists in the hierarchy with `K` slices. -/
def WireId.Valid (L n K : ℕ) : WireId → Prop
  | .nn x _ => x.Valid L n K
  | .up x => x.Valid L n K ∧ x.k + 1 < K

/-- Euclidean distance in `ℝ²`. -/
noncomputable def eucl (a b : ℝ × ℝ) : ℝ := Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

/-- Two points of `ℝ²` represent the same point of the torus `ℝ²/Lℤ²`. -/
def TorusEq (L : ℕ) (a b : ℝ × ℝ) : Prop := ∃ m : ℤ × ℤ, a.1 = b.1 + L * m.1 ∧ a.2 = b.2 + L * m.2

/-- Euclidean distance on the torus `ℝ²/Lℤ²`. -/
noncomputable def torusDistR (L : ℕ) (a b : ℝ × ℝ) : ℝ :=
  ⨅ m : ℤ × ℤ, eucl a (b.1 + L * m.1, b.2 + L * m.2)

/-- Euclidean length of a polygonal path. -/
noncomputable def pathLength : List (ℝ × ℝ) → ℝ
  | a :: b :: rest => eucl a b + pathLength (b :: rest)
  | _ => 0

/-- A point of the torus lies on a polygonal path: it is (mod `Lℤ²`) a point of one of its
segments. -/
def OnPath (L : ℕ) (z : ℝ × ℝ) (w : List (ℝ × ℝ)) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < w.length) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
    TorusEq L z (w[i] + s • (w[i + 1] - w[i]))

/-- A two-dimensional layout of the toric-code hierarchy: positions of the sites (lifts to
`ℝ²` of points of the torus) and a polygonal path for every wire, from the position of its first
endpoint to the position of its second endpoint (mod `Lℤ²`). -/
structure HLayout (L n K : ℕ) where
  pos : HSite → ℝ × ℝ
  wire : WireId → List (ℝ × ℝ)
  ends_nn : ∀ x d, x.Valid L n K → ∃ a b, (wire (.nn x d)).head? = some a ∧
    (wire (.nn x d)).getLast? = some b ∧ TorusEq L a (pos x) ∧ TorusEq L b (pos (x.nbr L n d))
  ends_up : ∀ x, x.Valid L n K → x.k + 1 < K → ∃ a b, (wire (.up x)).head? = some a ∧
    (wire (.up x)).getLast? = some b ∧ TorusEq L a (pos x) ∧ TorusEq L b (pos (x.parent n))

end LocalDecodersFT


