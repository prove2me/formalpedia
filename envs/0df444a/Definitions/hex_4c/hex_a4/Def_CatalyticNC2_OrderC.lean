-- Prove2me | Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
-- name    : CatalyticNC2_OrderC
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T09:52:22.280332+00:00
-- url     : https://prove2.me/theorems/4ca4740c-27dd-5475-a52e-3a21d1e79e70
-- title:
--   A concrete balanced cyclic order: the sorted listing and the split listing
-- statement:
--   This file gives an explicit cyclic ordering for the Balanced-Order Lemma, in a form a program can compute by scanning positions.
--
--   Let $S$ be a finite set of positions with $N$ elements and $m=(N-1)/2$. A **right end** of $S$ is a position $x\in S$ with $x+1\notin S$. The position of an element in the listing of $S$ is given by one of two rules.
--
--   1. **Sorted listing.** The position of $x$ is the number of elements of $S$ below $x$.
--
--   2. **Split listing.** It is used exactly when $S$ has $64$ right ends and contains $m+3$ consecutive positions. Let $C=\{p,\dots,r-1\}$ be the maximal interval of $S$ of length at least $m+3$, let $D=S\setminus C$ with $d=|D|$, let $g$ be the smallest right end of $D$, and put
--   $$n_1=m+1-\#\{y\in D:y<g\},\qquad q=p+n_1 .$$
--   The listing is $p,\dots,q-1$, then $D$ in increasing order, then $q,\dots,r-1$. So the position of $x$ is $x-p$ for $p\le x<q$; it is $n_1+d+(x-q)$ for $q\le x<r$; and it is $n_1+\#\{y\in D:y<x\}$ for $x\in D$.
--
--   For a set $X$ of positions of a matrix word, the listing of $X$ puts at position $i$ the element whose position, computed by these rules, is $i$.
--
--   The split listing handles the one case in which the sorted listing can fail: when a single interval holds more than half of the set.
--
--   **Formalization Note** All quantities are defined by explicit finite expressions (cardinalities of filtered sets, least elements), without choice. In the split case $g$ receives position $m+1$.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 4, Lemma 2.1 (a canonical cyclic ordering; the construction here differs from the greedy chunk ordering of the source)

import Mathlib

/-!
# A concrete balanced cyclic order

Positions are natural numbers. Let `S` be a finite set of positions with `N = |S|`
elements and `m = (N - 1) / 2`. This file gives an explicit position function
`rankN S`, which numbers the elements of `S` as `0, 1, …, N - 1`, by one of two rules.

* **Sorted listing.** The position of `x` is the number of elements of `S` below `x`.
* **Split listing**, used exactly when `useSplit S` holds: `S` has exactly 64 right ends
  and contains `m + 3` consecutive positions. Let `C = {p, …, r - 1}` be the maximal
  interval of `S` of length at least `m + 3`, let `D = S \ C` with `d = |D|`, let `g` be
  the smallest right end of `D`, let `n₁ = m + 1 - #{y ∈ D | y < g}` and `q = p + n₁`.
  The listing is `p, …, q - 1`, then `D` in increasing order, then `q, …, r - 1`.

For a set `X` of positions in `Fin w`, `rankC X` is `rankN` of the set of values of `X`,
and `ordC w hw X i` is the element of `X` at position `i`.
-/

namespace CatalyticNC2

/-- The right ends of `S`: the positions `x ∈ S` with `x + 1 ∉ S`. A finite set is a
union of at most `k` intervals exactly when it has at most `k` right ends. -/
def rightEnds (S : Finset ℕ) : Finset ℕ := S.filter fun x => x + 1 ∉ S

/-- The number of elements of `S` that are smaller than `x`. -/
def rankIn (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter fun y => y < x).card

/-- The number `m = (|S| - 1) / 2`, so that `|S| = 2 m + 1` when `|S|` is odd. -/
def halfCard (S : Finset ℕ) : ℕ := (S.card - 1) / 2

/-- The positions `x ∈ S` such that all `m + 3` positions `x, x + 1, …, x + m + 2` lie
in `S`, where `m = halfCard S`. -/
def longStarts (S : Finset ℕ) : Finset ℕ :=
  S.filter fun x => Finset.Ico x (x + halfCard S + 3) ⊆ S

/-- The split listing is used: `S` has exactly 64 right ends and contains `m + 3`
consecutive positions, where `m = halfCard S`. Otherwise the sorted listing is used. -/
def useSplit (S : Finset ℕ) : Prop := (rightEnds S).card = 64 ∧ (longStarts S).Nonempty

instance (S : Finset ℕ) : Decidable (useSplit S) := by unfold useSplit; infer_instance

/-- The left end `p` of the long interval `C = {p, …, r - 1}`: the least `x` such that
`x, x + 1, …, x + m + 2` all lie in `S` (and `0` if there is no such `x`). -/
def splitP (S : Finset ℕ) : ℕ :=
  if h : (longStarts S).Nonempty then (longStarts S).min' h else 0

/-- Above any position `p` there is a position outside the finite set `S`. -/
theorem exists_ge_notMem (S : Finset ℕ) (p : ℕ) : ∃ y, p ≤ y ∧ y ∉ S :=
  ⟨p + S.sup id + 1, by omega, fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega⟩

/-- The end `r` of the long interval `C = {p, …, r - 1}`: the least position `y ≥ p`
with `y ∉ S`, where `p = splitP S`. -/
def splitR (S : Finset ℕ) : ℕ := Nat.find (exists_ge_notMem S (splitP S))

/-- The rest `D = S \ C` of `S` outside the long interval `C = {p, …, r - 1}`. -/
def splitD (S : Finset ℕ) : Finset ℕ := S \ Finset.Ico (splitP S) (splitR S)

/-- The smallest right end `g` of `D = splitD S` (and `0` if `D` is empty). -/
def splitG (S : Finset ℕ) : ℕ :=
  if h : (rightEnds (splitD S)).Nonempty then (rightEnds (splitD S)).min' h else 0

/-- The length `n₁ = m + 1 - #{y ∈ D | y < g}` of the first piece `{p, …, q - 1}` of
the long interval, where `m = halfCard S`, `D = splitD S` and `g = splitG S`. With this
choice `g` receives position `m + 1` in the split listing. -/
def splitN1 (S : Finset ℕ) : ℕ := halfCard S + 1 - rankIn (splitD S) (splitG S)

/-- The split point `q = p + n₁` of the long interval. -/
def splitQ (S : Finset ℕ) : ℕ := splitP S + splitN1 S

/-- The position of `x` in the split listing `p, …, q - 1`, then `D` in increasing
order, then `q, …, r - 1`. With `d = |D|`:
* if `p ≤ x < q`, the position is `x - p`;
* if `q ≤ x < r`, the position is `n₁ + d + (x - q)`;
* otherwise (for `x ∈ D`), the position is `n₁ + #{y ∈ D | y < x}`. -/
def splitRank (S : Finset ℕ) (x : ℕ) : ℕ :=
  if splitP S ≤ x ∧ x < splitR S then
    if x < splitQ S then x - splitP S
    else splitN1 S + (splitD S).card + (x - splitQ S)
  else splitN1 S + rankIn (splitD S) x

/-- The position of `x` in the concrete listing of `S`: the split listing if
`useSplit S`, and the sorted listing otherwise. -/
def rankN (S : Finset ℕ) (x : ℕ) : ℕ :=
  if useSplit S then splitRank S x else rankIn S x

/-- The position of `x` in the concrete listing of a set `X` of positions in `Fin w`:
`rankN` applied to the set of values of `X` and the value of `x`. -/
def rankC {w : ℕ} (X : Finset (Fin w)) (x : Fin w) : ℕ :=
  rankN (X.map Fin.valEmbedding) x

/-- The concrete listing of `X`: `ordC w hw X i` is the element `x ∈ X` with
`rankC X x = i` (and position `0` if there is no such element). -/
def ordC (w : ℕ) (hw : 0 < w) (X : Finset (Fin w)) (i : ℕ) : Fin w :=
  if h : (X.filter fun x => rankC X x = i).Nonempty then
    (X.filter fun x => rankC X x = i).min' h
  else ⟨0, hw⟩

end CatalyticNC2


