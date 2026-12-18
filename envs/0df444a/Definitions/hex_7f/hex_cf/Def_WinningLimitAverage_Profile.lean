-- Prove2me | Definitions.hex_7f.hex_cf.Def_WinningLimitAverage_Profile
-- name    : WinningLimitAverage_Profile
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:22.358938+00:00
-- url     : https://prove2.me/theorems/7fcf7d4b-0e78-5a7d-b151-212b5f274203
-- title:
--   Profiles of strict rankings, $a \succ_{\mathcal P} b$, $S \succ_{\mathcal P} a$, $a \succ_{\mathcal P} S$, and Definitions 2.1–2.2 ($\alpha$-winning, $\alpha$-dominating)
-- statement:
--   An election has $m$ candidates $[m]=\{1,\dots,m\}$ and $n$ voters $[n]$. Each voter $v$ has a strict linear order $R_v$ over $[m]$; a **profile** is $\mathcal P=(R_v)_{v\in[n]}$. For candidates $a,b$ and a committee $S\subseteq[m]$:
--   $$a\succ_{\mathcal P}b=\{v: a\succ_{R_v}b\},\qquad S\succ_{\mathcal P}a=\{v:\exists c\in S,\ c\succ_{R_v}a\},\qquad a\succ_{\mathcal P}S=\{v:\forall c\in S,\ a\succ_{R_v}c\}.$$
--
--   **Definition 2.1.** $S\subseteq[m]$ is **$\alpha$-winning** in $\mathcal P$ if $|S\succ_{\mathcal P}a|\ge\alpha n$ for every $a\in[m]\setminus S$.
--
--   **Definition 2.2.** $S\subseteq[m]$ is **$\alpha$-dominating** in $\mathcal P$ if for every $a\in[m]\setminus S$ there is $b\in S$ with $|b\succ_{\mathcal P}a|\ge\alpha n$.
--
--   **Formalization Note** Candidates are `Fin m`, voters `Fin n` (0-based). A ranking is a permutation read as a position map: `P v a < P v b` means voter $v$ prefers $a$ to $b$. Voter counts are compared with the real number $\alpha n$.
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, §2, printed pp. 6–7, PDF 7–8

import Mathlib

namespace WinningLimitAverage

/-- A strict linear preference order (ranking) over the candidates `[m]`, written as a position
map: `R a` is the position of candidate `a` in the ranking, `0` being the most preferred
position, so `R a < R b` means `a ≻_R b` (Lin, Qin, Wang, Xia, arXiv:2602.04815v1, §2,
printed p. 6, PDF 7).

**Formalization Note** Candidates `1, …, m` are `Fin m` (candidate `a` is the paper's `a + 1`). -/
abbrev Ranking (m : ℕ) : Type := Equiv.Perm (Fin m)

/-- A **profile** `𝒫 = (R_v)_{v ∈ [n]}` with `n` voters and `m` candidates: every voter `v` has a
strict linear order `R_v` over `[m]` (§2, printed p. 6, PDF 7).

**Formalization Note** Voters `1, …, n` are `Fin n`. -/
abbrev Profile (n m : ℕ) : Type := Fin n → Ranking m

variable {n m : ℕ}

/-- `a ≻_𝒫 b := {v ∈ [n] : a ≻_{R_v} b}`, the voters who strictly prefer `a` to `b`
(§2, printed p. 6, PDF 7). -/
def prefVoters (P : Profile n m) (a b : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun v => P v a < P v b

/-- `S ≻_𝒫 a := {v ∈ [n] : S ≻_{R_v} a}`, the voters who prefer at least one candidate of the
committee `S ⊆ [m]` to `a` (§2, printed p. 6, PDF 7). -/
def committeePrefVoters (P : Profile n m) (S : Finset (Fin m)) (a : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ c ∈ S, P v c < P v a

/-- `a ≻_𝒫 S := {v ∈ [n] : a ≻_{R_v} S}`, the voters who prefer `a` to every candidate of `S`
(§2, printed p. 6, PDF 7). -/
def outsiderPrefVoters (P : Profile n m) (a : Fin m) (S : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∀ c ∈ S, P v a < P v c

/-- **Definition 2.1** (`α`-winning, printed p. 6, PDF 7). A committee `S ⊆ [m]` is `α`-winning in
the profile `𝒫` if `|S ≻_𝒫 a| ≥ α n` for every `a ∈ [m] ∖ S`.

**Formalization Note** The voter count is compared with the real number `α n`. -/
def IsAlphaWinning (P : Profile n m) (α : ℝ) (S : Finset (Fin m)) : Prop :=
  ∀ a : Fin m, a ∉ S → α * (n : ℝ) ≤ ((committeePrefVoters P S a).card : ℝ)

/-- **Definition 2.2** (`α`-dominating, printed p. 7, PDF 8). A committee `S ⊆ [m]` is
`α`-dominating in `𝒫` if for every `a ∈ [m] ∖ S` there is a single `b ∈ S` with `|b ≻_𝒫 a| ≥ α n`.

**Formalization Note** The voter count is compared with the real number `α n`. -/
def IsAlphaDominating (P : Profile n m) (α : ℝ) (S : Finset (Fin m)) : Prop :=
  ∀ a : Fin m, a ∉ S → ∃ b ∈ S, α * (n : ℝ) ≤ ((prefVoters P b a).card : ℝ)

end WinningLimitAverage


