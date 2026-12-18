-- Prove2me | Definitions.hex_9a.hex_90.Def_LearnFairAlloc_Knife
-- name    : LearnFairAlloc_Knife
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:22.32177+00:00
-- url     : https://prove2.me/theorems/9a901924-9cb7-50c3-a577-4b80d9f82d52
-- title:
--   Knife positions, the knife family, basic bundles and boundary items (Sections 5.1.2–5.1.4)
-- statement:
--   Items are $0,\dots,m-1$; item $x$ is the paper's item at position $x+1$. A knife position $k=(k_1,\dots,k_{n-1})$ has coordinates on the grid $\{1/2,1,3/2,\dots,m,m+1/2\}$ and is stored doubled, $d_j=2k_{j+1}\in\{1,\dots,2m+1\}$. It is *valid* if every coordinate lies on the grid and the coordinates are nondecreasing. With $D_0=1$, $D_j=2k_j$ for $1\le j\le n-1$ and $D_n=2m+1$, the bundle $P(k)_b$ ($b=1,\dots,n$) consists of the items at positions $p$ with $D_{b-1}<2p<D_b$. An integral knife covers its item, which then lies in no bundle.
--
--   The family $k^1,\dots,k^n$ starts at $k^1$, and $k^{i+1}$ is $k^i$ with knife $i$ moved right by $1/2$. Thus $k^t$ is $k^1$ with knives $1,\dots,t-1$ moved, and a moved knife may sit at $m+1$. The *basic bundle* at position $b$ is $P^{basic}_b=\bigcap_{t=1}^n P(k^t)_b$. The *boundary items* are $R=M\setminus\bigcup_b P^{basic}_b$.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Sections 5.1.2–5.1.4, pp. 17–18 (PDF 18–19)

import Mathlib

/-!
# Knife positions, knife families, basic bundles and boundary items

Liu, Kempe and Micha, arXiv:2606.31457v3, Sections 5.1.2–5.1.4, pp. 17–18 (PDF 18–19).

Conventions (doubled coordinates).
* Items are `Fin m`; item `x` is the paper's item at position `x.val + 1`.
* The paper's knife position `k = (k_1, …, k_{n−1})` has coordinates on the grid
  `{1/2, 1, 3/2, …, m, m + 1/2}`. We store `d : Fin (n − 1) → ℕ` with `d j = 2 k_{j+1}`, so
  `d j ∈ {1, …, 2m + 1}`; an odd value is a cut between two items, an even value `2x` covers the
  item at position `x`.
* With the paper's conventions `k_0 = 1/2` and `k_n = m + 1/2`, the item at position `p` lies in
  the bundle `P(k)_j` iff `k_{j−1} < p < k_j`; in doubled coordinates `D_{j−1} < 2p < D_j`, with
  `D_0 = 1` and `D_n = 2m + 1` (`knifeExt`). Bundles are indexed by `b : Fin n` (paper `b + 1`).
* "Fix any valid knife position" (p. 17, PDF 18) is not defined in the paper; we read *valid*
  as: all coordinates on the grid and nondecreasing (`IsValidKnifePos`).
* The family `k^1, …, k^n` (p. 17, PDF 18): `k^{i+1}` is `k^i` with knife `i` moved right by
  `1/2`, i.e. `k^t` is `k^1` with knives `1, …, t − 1` moved right by `1/2`. With `t : Fin n`
  standing for the paper's `k^{t+1}`, the knives with array index `< t` are moved (`+1` in
  doubled coordinates). A moved knife may sit at `m + 1` (`2m + 2`); bundles are always
  intersected with the items `1, …, m`.
-/

namespace LearnFairAlloc

/-- A valid (doubled) knife position: every coordinate lies in `{1, …, 2m + 1}` (the grid
`{1/2, …, m + 1/2}` doubled) and the coordinates are nondecreasing. -/
def IsValidKnifePos (n m : ℕ) (d : Fin (n - 1) → ℕ) : Prop :=
  (∀ j, 1 ≤ d j ∧ d j ≤ 2 * m + 1) ∧ Monotone d

/-- The extended doubled knife sequence `D_0 = 1`, `D_j = d (j − 1)` for `1 ≤ j ≤ n − 1`,
`D_j = 2m + 1` for `j ≥ n`. -/
def knifeExt (n m : ℕ) (d : Fin (n - 1) → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 1 else if h : j - 1 < n - 1 then d ⟨j - 1, h⟩ else 2 * m + 1

/-- The bundle `P(k)_{b+1}` of the partial interval partition induced by the (doubled) knife
position `d`: the items at positions `p = x + 1` with `D_b < 2p < D_{b+1}`. Items covered by an
integral knife belong to no bundle. -/
def partBundle (n m : ℕ) (d : Fin (n - 1) → ℕ) (b : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun x : Fin m =>
    knifeExt n m d b.val < 2 * (x.val + 1) ∧ 2 * (x.val + 1) < knifeExt n m d (b.val + 1)

/-- The knife family (p. 17, PDF 18): `knifeFamily n m d t` is the paper's `k^{t+1}`, i.e. `d`
with the knives of array index `< t` moved right by one half (`+1` doubled). -/
def knifeFamily (n m : ℕ) (d : Fin (n - 1) → ℕ) (t : Fin n) : Fin (n - 1) → ℕ :=
  fun j => d j + if j.val < t.val then 1 else 0

/-- The basic bundle at position `b + 1` (p. 18, PDF 19): `P^basic_{b+1} = ⋂_t P(k^t)_{b+1}`. -/
def basicBundle (n m : ℕ) (d : Fin (n - 1) → ℕ) (b : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun x : Fin m => ∀ t : Fin n, x ∈ partBundle n m (knifeFamily n m d t) b

/-- The boundary items (p. 18, PDF 19): `R = M \ ⋃_b P^basic_b`. -/
def boundaryItems (n m : ℕ) (d : Fin (n - 1) → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x : Fin m => ∀ b : Fin n, x ∉ basicBundle n m d b

end LearnFairAlloc


