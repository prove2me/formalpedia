-- Prove2me | Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
-- name    : BorgersOpenQuestion_Dominance
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:59:15.979459+00:00
-- url     : https://prove2.me/theorems/3e508d67-dbae-5d30-ac0b-a5684741eac7
-- title:
--   Stochastic mechanisms, strict dominance and the sets UD^k, UD and UD∞
-- statement:
--   A stochastic mechanism $M=\langle S,g\rangle$ (p. 5) has a strategy set $S_i$ for each agent and an outcome function $g:\times_iS_i\to\Delta(Z)$. Finiteness of the $S_i$ is a hypothesis of the theorems that need it.
--
--   1. **Strict dominance** (p. 5): $s_i$ is strictly dominated on $\tilde S=\times_j\tilde S_j$ at the cardinal state $u$ iff some $s_i'$ in the full $S_i$ (pure domination) satisfies $U_i[g(s_i',s_{-i})]>U_i[g(s_i,s_{-i})]$ for every $s_{-i}\in\tilde S_{-i}$.
--   2. **Iterated deletion** (p. 5): $UD^1_i(M,u)$ = strategies not strictly dominated on $S$; $UD^{k+1}_i(M,u)$ = strategies of $UD^k_i(M,u)$ not strictly dominated on $\times_jUD^k_j(M,u)$. In Lean `udk g u k i` with `udk g u 0 i = S_i`, so `udk g u k i` $=UD^k_i(M,u)$ for $k\ge1$.
--   3. $UD(M,u)=\times_iUD^1_i(M,u)$ and $UD^\infty(M,u)=\times_i\bigcap_{k\ge1}UD^k_i(M,u)$, sets of strategy profiles.
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Section 2, p. 5

import Mathlib
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model

namespace BorgersOpenQuestion

/-!
# Stochastic mechanisms, strict dominance, `UD^k`, `UD` and `UD∞`

Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Section 2, p. 5.

**Formalization Note.**
* A stochastic mechanism `M = ⟨S, g⟩` is a family of strategy types `S : I → Type*` with an
  outcome function `g : (∀ i, S i) → Lottery Z` on strategy profiles. Finiteness of the strategy
  sets (Sections 2–5, footnote 1) is not part of these definitions: each theorem states it as
  `∀ i, Finite (S i)`; Theorem 5 (Section 6) allows any strategy types.
* `StrictlyDominatedOn g u T i si` is the paper's "`s_i` is strictly dominated on `S̃ = ×_j T_j` in
  `M` at `u`" (p. 5): some `s'_i` from the **full** `S_i` (pure domination, footnote 2) gives `i`
  strictly higher expected utility than `s_i` against every `s_{-i} ∈ S̃_{-i}`. An opponents'
  profile `s_{-i}` is encoded as a full profile `s` with `s j ∈ T j` for `j ≠ i`, whose `i`-th
  coordinate is overwritten (`Function.update s i ·`); `T i` itself plays no role, as in the paper.
* `udk g u k i` is `UD^k_i(M, u)` for `k ≥ 1`, with the convention `udk g u 0 i = S_i`, so
  `udk g u 1 i = UD^1_i(M, u)` (not dominated on `S`) and `udk g u (k+1) i` keeps the strategies
  of `udk g u k i` not dominated on `×_j udk g u k j` — exactly the paper's recursion.
* `UD g u = ×_i UD^1_i(M, u)` and `UDInf g u = ×_i ⋂_{k ≥ 1} UD^k_i(M, u)` are sets of strategy
  profiles (`Set.pi Set.univ`).
-/

variable {I Z : Type*} [DecidableEq I] [Fintype Z]

/-- `s_i` is strictly dominated on `×_j T j` in `M = ⟨S, g⟩` at the cardinal state `u` (p. 5):
`∃ s'_i ∈ S_i, U_i[g(s'_i, s_{-i})] > U_i[g(s_i, s_{-i})]` for every `s_{-i} ∈ ×_{j≠i} T j`. -/
def StrictlyDominatedOn {S : I → Type*} (g : ((i : I) → S i) → Lottery Z) (u : I → Z → ℝ)
    (T : (i : I) → Set (S i)) (i : I) (si : S i) : Prop :=
  ∃ si' : S i, ∀ s : (j : I) → S j, (∀ j, j ≠ i → s j ∈ T j) →
    expectedUtility (u i) (g (Function.update s i si)) <
      expectedUtility (u i) (g (Function.update s i si'))

/-- `UD^k_i(M, u)` (p. 5), with `udk g u 0 i = S_i`: `udk g u (k+1) i` is the set of
`s_i ∈ udk g u k i` not strictly dominated on `×_j udk g u k j`. For `k ≥ 1` this is the paper's
`UD^k_i(M, u)`. -/
def udk {S : I → Type*} (g : ((i : I) → S i) → Lottery Z) (u : I → Z → ℝ) :
    ℕ → (i : I) → Set (S i)
  | 0 => fun _ => Set.univ
  | k + 1 => fun i => {si | si ∈ udk g u k i ∧ ¬ StrictlyDominatedOn g u (udk g u k) i si}

/-- `UD(M, u) = ×_i UD^1_i(M, u)` (p. 5): profiles surviving one round of deletion. -/
def UD {S : I → Type*} (g : ((i : I) → S i) → Lottery Z) (u : I → Z → ℝ) :
    Set ((i : I) → S i) :=
  Set.pi Set.univ (fun i => udk g u 1 i)

/-- `UD∞(M, u) = ×_i ⋂_{k ≥ 1} UD^k_i(M, u)` (p. 5): profiles surviving iterated deletion. -/
def UDInf {S : I → Type*} (g : ((i : I) → S i) → Lottery Z) (u : I → Z → ℝ) :
    Set ((i : I) → S i) :=
  Set.pi Set.univ (fun i => ⋂ k : ℕ, udk g u (k + 1) i)

end BorgersOpenQuestion


