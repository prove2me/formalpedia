-- Prove2me | Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
-- name    : OrderTrotter_Pattern
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:48.39414+00:00
-- url     : https://prove2.me/theorems/2e653293-464c-5868-9497-a613be91ca30
-- title:
--   Permutations, the ordering pattern $c(\pi)$, the relative order $\sigma_{\pi,k,l}$, $m$-translation-invariant permutations
-- statement:
--   A permutation $\pi\in S_n$ is read as the sequence $\pi(1,\dots,n)=(\pi(1),\dots,\pi(n))$, $\pi(j)$ the label in position $j$. Definition 1: $c(\pi)\in\{0,1\}^{n-1}$ with $c(\pi)_k=1$ iff $k$ appears before $k+1$. Definition 2: $\sigma_{\pi,k,l}\in S_{l+1}$ is the relative order of $k,\dots,k+l$ within $\pi$ (labels relabelled $1,\dots,l+1$). Definition 3: $\pi$ is $m$-translation-invariant if $c(\pi)_j=c(\pi)_{j+m}$ whenever both indices lie in $\{1,\dots,n-1\}$. Also: the substring $(c_j,\dots,c_{j+p-1})$ of a pattern, a pattern $c'\in\{0,1\}^p$ as a 1-based function, and a canonical label sequence with a given pattern (put $k+1$ after all earlier labels if $c_k=1$, before them if $c_k=0$).
--
--   **Formalization Note** `π : Equiv.Perm (Fin n)` maps 0-based positions to 0-based labels; `pattern π : ℕ → Bool` is `false` outside $1\le k\le n-1$, so $c(\pi)=c(\pi')$ is equality of functions. `relOrder π k l` is `Tuple.sort` of the positions of $k,\dots,k+l$: it lists the offsets in increasing order of position, which is Definition 2 (Lemma 1 asserts this property).
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Definitions 1-3, p. 4

import Mathlib

set_option autoImplicit false

/-!
Permutations and consecutive-label ordering patterns (arXiv:2610.03672v1, Section II A,
Definitions 1-3, p. 4).

A permutation `π ∈ S_n` is an `Equiv.Perm (Fin n)` read as the sequence
`π(1, 2, …, n) = (π(1), …, π(n))`: `π(j)` is the (1-based) label in (1-based) position `j`, so the
0-based permutation maps position `j − 1` to label `π(j) − 1`. Labels and positions are natural
numbers below; out-of-range arguments give junk values that no statement uses.
-/

namespace OrderTrotter

/-- `π(j) := π(1, 2, …, n)_j`, the label in position `j` (`1 ≤ j ≤ n`; `0` otherwise). -/
def label {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ n then (π ⟨j - 1, by omega⟩ : ℕ) + 1 else 0

/-- The position of the label `k` in `π(1, 2, …, n)` (`1 ≤ k ≤ n`; `0` otherwise). -/
def pos {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ n then (π.symm ⟨k - 1, by omega⟩ : ℕ) + 1 else 0

/-- Definition 1: the consecutive-label ordering pattern `c(π) ∈ {0,1}^{n−1}`, as a function of
`k ∈ {1, …, n−1}`: `c(π)_k = 1` (`true`) iff `k` appears before `k + 1` in `π(1, …, n)`.
Outside `1 ≤ k ≤ n − 1` the value is `false`, so `c(π) = c(π′)` is equality of functions. -/
def pattern {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Bool :=
  decide (1 ≤ k ∧ k + 1 ≤ n ∧ pos π k < pos π (k + 1))

/-- The label sequence `π(1, 2, …, n) = [π(1), …, π(n)]` as a list. -/
def seq {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun j : Fin n => (π j : ℕ) + 1

/-- Definition 2: the relative order `σ_{π,k,l} ∈ S_{l+1}` of `k, k+1, …, k+l` within `π`,
relabelled to `1, …, l+1` (label `k + a` becomes `a + 1`): the permutation listing the offsets
`a ∈ {0, …, l}` in increasing order of their positions in `π`, so that `k + a` appears before
`k + b` in `π` iff `a + 1` appears before `b + 1` in `σ_{π,k,l}`. -/
def relOrder {n : ℕ} (π : Equiv.Perm (Fin n)) (k l : ℕ) : Equiv.Perm (Fin (l + 1)) :=
  Tuple.sort (fun a : Fin (l + 1) => pos π (k + a))

/-- Definition 3: `π` is `m`-translation-invariant if `c(π)_j = c(π)_{j+m}` whenever both indices
lie in `{1, …, n − 1}`. -/
def IsTransInvPerm {n : ℕ} (m : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ j, 1 ≤ j → j + m + 1 ≤ n → pattern π j = pattern π (j + m)

/-- A pattern `c' ∈ {0,1}^p` (0-based `Fin p`) as a 1-based function `k ↦ c'_k`, `false` outside
`1 ≤ k ≤ p`. -/
def ofFin {p : ℕ} (c' : Fin p → Bool) (k : ℕ) : Bool :=
  if h : 1 ≤ k ∧ k ≤ p then c' ⟨k - 1, by omega⟩ else false

/-- The substring `(c_j, c_{j+1}, …, c_{j+p−1}) ∈ {0,1}^p` of a 1-based pattern `c`. -/
def substr (c : ℕ → Bool) (j p : ℕ) : Fin p → Bool :=
  fun i => c (j + i)

/-- A canonical label sequence on `1, …, m + 1` whose ordering pattern is `c_1, …, c_m`: start
from `[1]` and, for `k = 1, …, m`, put `k + 1` at the end if `c_k = 1` (after `k`) and at the
front if `c_k = 0` (before `k`). -/
def seqOfPattern (c : ℕ → Bool) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => if c (k + 1) then seqOfPattern c k ++ [k + 2] else (k + 2) :: seqOfPattern c k

end OrderTrotter


