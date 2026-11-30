-- Prove2me | Definitions.hex_76.hex_46.Def_CentralStrQ_Supp7_SyncStrings
-- name    : CentralStrQ_Supp7_SyncStrings
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T14:34:14.839283+00:00
-- url     : https://prove2.me/theorems/7646d122-3e19-59e2-b5f1-cf1f5c11d7a8
-- title:
--   Successors, distinguishing prefixes $\mathcal D(\tau,T,\mathsf S)$, $T^\infty$ and the strings $A_{\mathrm{str}}$
-- statement:
--   Notions used by the reductions of Section 7 that go through a $\tau$-synchronizing set (Kempa–Kociumaka).
--
--   * **Infinite power** (Section 3.1). For a nonempty string $T$, $T^\infty[i]=T[1+(i-1)\bmod |T|]$ for every $i\in\mathbb Z$; `infFactor T a b` is the fragment $T^\infty[a\,.\,.\,b)$.
--   * **Successor** (Definition 4.32). For a finite set $A$ and $x\le\max A$, $\mathrm{succ}_A(x)=\min\{x'\in A: x\le x'\}$ (`succSet`, which returns $0$ if no element of $A$ is $\ge x$).
--   * **Distinguishing prefixes** (Definition 4.33). For a text $T$ of length $n$, $\tau\in[1\,.\,.\,\lfloor n/2\rfloor]$ and a $\tau$-synchronizing set $\mathsf S$ of $T$, for every $j\in[1\,.\,.\,n-3\tau+2]\setminus\mathsf R(\tau,T)$, $\mathrm{DistPrefix}(j,\tau,T,\mathsf S)=T[j\,.\,.\,\mathrm{succ}_{\mathsf S}(j)+2\tau)$, and $\mathcal D(\tau,T,\mathsf S)$ is the set of all these strings (`distPrefix`, `distPrefixes`).
--   * **The strings $A_{\mathrm{str}}$** (Lemma 4.40). With $(s_i)_{i\in[1\,.\,.\,n_{\mathsf S}]}=\mathrm{LexSorted}(\mathsf S,T)$, $A_{\mathrm{str}}[i]=\overline{X_i}$ is the reversal of $X_i=T^\infty[s_i-\tau\,.\,.\,s_i+2\tau)$ (`syncStrings`; the overline is lost in the text layer of the manuscript).
--
--   **Formalization Note.** Positions are 1-based natural numbers; $T^\infty$ is indexed by integers. $\mathsf R(\tau,T)$, $\mathrm{LexSorted}$ and $s_i$ are the published `periodicPositions`, `lexSorted`, `sAt`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Section 3.1 p.13; Definitions 4.32–4.33 pp.31–32; Lemma 4.40 pp.32–33

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ

/-!
# Successors, distinguishing prefixes, the infinite power `T^∞`, and the strings `A_str`
(Section 3.1, Definitions 4.32 and 4.33, Lemma 4.40)

Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*,
STOC 2027 submission (manuscript sha256 dea2f74f…c96f346): Section 3.1, p.13 (PDF p.14);
Definitions 4.32 and 4.33, pp.31–32 (PDF pp.32–33); Lemma 4.40, pp.32–33 (PDF pp.33–34).

* p.13: "For every S ∈ Σ⁺, we define the infinite power S^∞ so that S^∞[i] = S[1 + (i − 1) mod |S|]
  for i ∈ ℤ."
* Definition 4.32: "For every x ∈ U satisfying x ≤ max A, we denote succ_A(x) = min{x′ ∈ A : x ≤ x′}."
* Definition 4.33: "For every j ∈ [1..n−3τ+2] \ R(τ,T), we denote DistPrefix(j, τ, T, S) :=
  T[j..succ_S(j)+2τ). We then let D(τ, T, S) := {DistPrefix(j, τ, T, S) : j ∈ [1..n−3τ+2] \ R(τ,T)}."
* Lemma 4.40 (and Lemmas 7.3, 7.12, 7.25, 7.34): with `(s_i)_{i∈[1..n_S]} = LexSorted(S, T)`,
  `A_str[i] = rev(X_i)` where `X_i = T^∞[s_i − τ..s_i + 2τ)` (the reversal is printed as an overline,
  which the text layer of the manuscript drops).

**Formalization Note.** Positions are 1-based natural numbers, except that `T^∞` is indexed by
integers. `succSet A x` is `0` when no element of `A` is `≥ x` (never used: Definition 4.32 only
applies when `x ≤ max A`). `infFactor T a b = T^∞[a..b)` (empty when `b ≤ a`). The default value of
`infPow` on the empty string is never used. `s_i` is the published `sAt` and `LexSorted` the
published `lexSorted`; `R(τ, T)` is the published `periodicPositions`.
-/

/-- `succ_A(x) = min{x′ ∈ A : x ≤ x′}` (Definition 4.32); `0` if there is no such element. -/
def succSet (A : Finset ℕ) (x : ℕ) : ℕ :=
  if h : (A.filter (x ≤ ·)).Nonempty then (A.filter (x ≤ ·)).min' h else 0

variable {α : Type} [LinearOrder α]

/-- `DistPrefix(j, τ, T, S) = T[j..succ_S(j) + 2τ)` (Definition 4.33). -/
def distPrefix (τ : ℕ) (T : List α) (S : Finset ℕ) (j : ℕ) : List α :=
  factor T j (succSet S j + 2 * τ)

/-- `D(τ, T, S) = {DistPrefix(j, τ, T, S) : j ∈ [1..n−3τ+2] \ R(τ, T)}` (Definition 4.33). -/
def distPrefixes (τ : ℕ) (T : List α) (S : Finset ℕ) : Set (List α) :=
  {D | ∃ j ∈ Finset.Icc 1 (T.length + 2 - 3 * τ) \ periodicPositions τ T, D = distPrefix τ T S j}

/-- `T^∞[i] = T[1 + (i − 1) mod |T|]` for `i ∈ ℤ` (Section 3.1). -/
def infPow [Inhabited α] (T : List α) (i : ℤ) : α :=
  T.getD ((i - 1) % (T.length : ℤ)).toNat default

/-- `T^∞[a..b)` for integers `a ≤ b` (empty if `b ≤ a`). -/
def infFactor [Inhabited α] (T : List α) (a b : ℤ) : List α :=
  (List.range (b - a).toNat).map fun t => infPow T (a + t)

/-- `A_str[1..n_S]` with `A_str[i] = rev(T^∞[s_i − τ..s_i + 2τ))`, where
`(s_i)_{i ∈ [1..n_S]} = LexSorted(S, T)` (Lemma 4.40). -/
def syncStrings [Inhabited α] (τ : ℕ) (T : List α) (S : Finset ℕ) : List (List α) :=
  (List.range' 1 S.card).map fun i =>
    (infFactor T ((sAt T S i : ℤ) - τ) ((sAt T S i : ℤ) + 2 * τ)).reverse

end CentralStrQ.Supplement


