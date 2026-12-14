-- Prove2me | Definitions.hex_45.hex_91.Def_ZagierMZV
-- name    : ZagierMZV
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T15:15:20.601399+00:00
-- url     : https://prove2.me/theorems/4591f90c-1154-5288-8be5-ea7ea876a1c5
-- title:
--   Multiple zeta values, weight spaces and the dimension sequence of Zagier's conjecture (OpenAI's Zagier challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/ZagierMZV.lean` (openai/math, result family 382), copied unchanged except that `import Mathlib` is narrowed to the one Mathlib module they use (each definition elaborates to the same term). The paper defines multiple zeta values on p. 1: “In general, for an *admissible* index $u = (n_1, \dots, n_r)$, meaning that the $n_i$ are positive integers and $n_r \ge 2$, we put $\zeta(u) = \sum_{0<m_1<\cdots<m_r} \frac{1}{m_1^{n_1} \cdots m_r^{n_r}}$. Its *weight* is $n_1 + \cdots + n_r$.” It includes the empty word: “We include the empty word, of weight zero and value $1$.” The formula these definitions serve is on pp. 1–2: “To compute the dimension $d_w$ in weight $w$ over either field, separate the nonempty Hoffman words according to their last letter. This gives $d_w = d_{w-2} + d_{w-3}$ for $w \ge 1$, with $d_0 = 1$ and $d_j = 0$ for $j < 0$. Equivalently, $\sum_{w \ge 0} d_w t^w = \frac{1}{1 - t^2 - t^3}$. Zagier conjectured this formula over $\mathbb{Q}$.”
--
--   **Multiple zeta values.** `multiZeta` takes a list of natural numbers $(s_1, \dots, s_k)$ and gives the real number $\sum_{n_1 > n_2 > \cdots > n_k > 0} n_1^{-s_1} \cdots n_k^{-s_k}$, computed by the iterated sums `multiZeta` (outer `tsum` over the largest index) and `multiZeta.aux` (finite inner sums); `multiZeta []` is $1$. The first entry of the list belongs to the largest summation index. The paper's $\zeta(n_1, \dots, n_r)$ on p. 1 sums over $0 < m_1 < \cdots < m_r$ with exponent $n_i$ on $m_i$, so its last entry belongs to the largest index: `multiZeta` applied to a list is the paper's value for the reversed list. The sum is a genuine multiple zeta value for admissible lists; for others, a non-summable `tsum` is $0$ in Lean.
--
--   **Weight and admissibility.** `weight s` is the sum of the entries. A list is `AdmissibleIndex` if it is empty, or its first entry is at least $2$ and all entries are positive; in this order of indices that is the paper's condition “$n_r \ge 2$”, and the reversal turns the paper's admissible indices into these and back.
--
--   **Weight spaces.** `mzvSetOfWeight n` is the set of values `multiZeta s` over admissible `s` of weight $n$, and `mzvSpanOfWeight n` is its $\mathbb Q$-linear span in $\mathbb R$.
--
--   **The dimension sequence.** `zagierDim` is defined by $d_0 = 1$, $d_1 = 0$, $d_2 = 1$ and $d_{n+3} = d_{n+1} + d_n$, which is the paper's recursion $d_w = d_{w-2} + d_{w-3}$ for $w \ge 3$ with its values $d_0 = 1$, $d_1 = d_{-1} + d_{-2} = 0$, $d_2 = d_0 + d_{-1} = 1$.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf, p. 2, §1.1 (equation (1.1), the dimension sequence); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ZagierMZV.lean (result family 382), Apache License 2.0

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Zagier's Conjecture on Multiple Zeta Values

*References:*
- [Za94] Zagier, Don. "Values of zeta functions and their applications."
  First European Congress of Mathematics Paris, July 6–10, 1992: Vol. II: Invited Lectures (Part 2). Basel: Birkhäuser Basel, 1994.
- [Co18] Combariza, Germán AG. "A few conjectures about the multiple zeta values."
  ACM Communications in Computer Algebra 52.1 (2018): 11-20.
- [Te02] T. Terasoma. Mixed Tate motives and multiple zeta values. Invent. Math., 149(2):339–369, 2002.
- [DG05] P. Deligne and A. Goncharov. Groupes fondamentaux motiviques de Tate mixte. Ann. Sci.
  Ecole Norm. Sup. (4), 38(1):1–56, 2005.
- [OEIS A000931](https://oeis.org/A000931)
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV

open Finset BigOperators

/--
The multiple zeta value $\zeta(s_1, s_2, \ldots, s_k)$, defined as
$$\zeta(s_1, \ldots, s_k) = \sum_{n_1 > n_2 > \cdots > n_k > 0}
\frac{1}{n_1^{s_1} n_2^{s_2} \cdots n_k^{s_k}}.$$
The argument is a list of positive natural numbers. The value is well-defined (i.e. the series
converges) when the first entry is at least 2, but we define it for all inputs.
For the empty list, `multiZeta [] = 1` (the empty product convention).
-/
noncomputable def multiZeta : List ℕ → ℝ
  | [] => 1
  | s :: rest => ∑' n : ℕ, (1 / (n + 1 : ℝ) ^ s) * multiZeta.aux rest n
where
  /-- Auxiliary function for `multiZeta`: computes the inner sum
  $\sum_{n_2 > \cdots > n_k > 0, n_2 < \text{bound}} \frac{1}{n_2^{s_2} \cdots n_k^{s_k}}$. -/
  aux : List ℕ → ℕ → ℝ
  | [], _ => 1
  | s :: rest, bound => ∑ m ∈ Finset.range bound, (1 / (m + 1 : ℝ) ^ s) * aux rest m

/-- The *weight* of an MZV index $(s_1, \ldots, s_k)$ is $s_1 + \cdots + s_k$. -/
def weight (s : List ℕ) : ℕ := s.sum

/--
An MZV index is *admissible* if it is either empty or if the first entry is at least 2
and all entries are positive. The empty list convention ensures $\mathcal{Z}_0 = \mathbb{Q}$.
-/
def AdmissibleIndex : List ℕ → Prop
  | [] => True
  | s₁ :: rest => 1 < s₁ ∧ ∀ sᵢ ∈ rest, 0 < sᵢ

/-- The set of all MZV values of weight $n$. -/
def mzvSetOfWeight (n : ℕ) : Set ℝ :=
  multiZeta '' {s | AdmissibleIndex s ∧ weight s = n}

/-- The $\mathbb{Q}$-submodule of $\mathbb{R}$ spanned by all MZVs of weight $n$. -/
noncomputable def mzvSpanOfWeight (n : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (mzvSetOfWeight n)

/--
The conjectured Zagier dimension sequence $d_n$, defined by $d_0 = 1$, $d_1 = 0$, $d_2 = 1$,
and $d_n = d_{n-2} + d_{n-3}$ for $n \geq 3$.
-/
def zagierDim : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | (n + 3) => zagierDim (n + 1) + zagierDim n

end OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV


