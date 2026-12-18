-- Prove2me | Definitions.hex_71.hex_dd.Def_EqualPay_Alg4
-- name    : EqualPay_Alg4
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:33.19972+00:00
-- url     : https://prove2.me/theorems/71ddefef-f77b-5dbc-ae3c-f488937e8442
-- title:
--   Algorithm 4 (γ-equal-pay to equal-pay)
-- statement:
--   A **run of Algorithm 4** on input $(\gamma,\alpha^\star,S^\star)$: lines 1–6 as Algorithm 3 (return $\alpha_z=(\alpha^\star_z+1)/2$ for a large agent $z$ with $(1-\alpha^\star_z)f(S^\star_z)\ge4f(S^\star_{-z})$); else with $C=\{i:\alpha^\star_i=0\}$, if $f(S^\star|_C)\ge\frac12f(S^\star|_{A\setminus Z})$ return the zero contract; else with $N\leftarrow N\setminus(Z\cup C)$, if some $i\in N$ has $f(S^\star_i)\ge f(S^\star|_N)/(4\gamma)$ return $\alpha_i=3/4$ and $0$ elsewhere; else partition $N$ into $\lceil4\gamma\rceil$ groups of size at most $|N|/(2\gamma)$, pick a group $A_j$ maximizing $f(S^\star|_{A_j})$ and return $\frac32\max_{i'}\alpha^\star_{i'}$ on $A_j$, $0$ elsewhere. Choices are arbitrary.
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Algorithm 4, p. 32

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_e0.hex_be.Def_EqualPay_Alg3

set_option autoImplicit false

namespace EqualPay

variable {n m : ℕ}

/-- The internal choices of a run of Algorithm 4 and its output. -/
structure Alg4Trace (n : ℕ) where
  /-- The line it returns in: `6`, `10`, `15` or `20`. -/
  line : ℕ
  /-- The agent of line 3 (if `line = 6`) or of line 12 (if `line = 15`). -/
  pick : Fin n
  /-- The groups `A_1, …, A_{⌈4γ⌉}` of line 16 (indexed `0, …, ⌈4γ⌉ − 1`). -/
  groups : ℕ → Finset (Fin n)
  /-- The index `j` of line 17. -/
  jstar : ℕ
  /-- The returned contract. -/
  out : Fin n → ℝ

/-- `tr` is a run of **Algorithm 4** ("An `O(γ)`-approximation to γ-equal-pay via an equal-pay contract for XOS
`f`", arXiv:2601.15478v2, p. 32) on `I` with input `(γ, α⋆, S⋆)`: `N = A(S⋆)`, `Z = {i ∈ N | α⋆_i > 1/2}`;
lines 3–6 as in Algorithm 3; `C = {i ∈ A | α⋆_i = 0}` and if `f(S⋆|_C) ≥ ½ f(S⋆|_{A\Z})` return the zero contract
(lines 7–10); `N ← N \ (Z ∪ C)`; if some `i ∈ N` has `f(S⋆_i) ≥ f(S⋆|_N)/(4γ)` return `α_i = 3/4`, `α_j = 0`
otherwise (lines 12–15); else divide `N` into `⌈4γ⌉` groups with `|A_j| ≤ |N|/(2γ)` (line 16), take
`j ∈ argmax_j f(S⋆|_{A_j})` (line 17) and return `α_i = (3/2) max_{i'} α⋆_{i'}` on `A_j` and `0` elsewhere
(lines 18–20). Choices are arbitrary; a run takes the first applicable return. -/
def IsAlg4Run (I : Instance n m) (γ : ℝ) (αs : Fin n → ℝ) (Ss : Finset (Fin m)) (tr : Alg4Trace n) : Prop := by
  classical exact
  let N := I.agentsOf Ss
  let Z := N.filter fun i => 1 / 2 < αs i
  let C := Finset.univ.filter fun i => αs i = 0
  let N' := N \ (Z ∪ C)
  let large := ∃ z ∈ Z, 4 * I.f (I.rest Ss z) ≤ (1 - αs z) * I.f (I.part Ss z)
  let free := (1 / 2) * I.f (I.restrictAgents Ss (Finset.univ \ Z)) ≤ I.f (I.restrictAgents Ss C)
  let single := ∃ i ∈ N', I.f (I.restrictAgents Ss N') / (4 * γ) ≤ I.f (I.part Ss i)
  (tr.line = 6 ∧ tr.pick ∈ Z ∧ 4 * I.f (I.rest Ss tr.pick) ≤ (1 - αs tr.pick) * I.f (I.part Ss tr.pick) ∧
      tr.out = fun i => if i = tr.pick then (αs tr.pick + 1) / 2 else 0) ∨
  (tr.line = 10 ∧ ¬ large ∧ free ∧ tr.out = fun _ => 0) ∨
  (tr.line = 15 ∧ ¬ large ∧ ¬ free ∧ tr.pick ∈ N' ∧
      I.f (I.restrictAgents Ss N') / (4 * γ) ≤ I.f (I.part Ss tr.pick) ∧
      tr.out = fun i => if i = tr.pick then 3 / 4 else 0) ∨
  (tr.line = 20 ∧ ¬ large ∧ ¬ free ∧ ¬ single ∧
      (∀ j < ⌈4 * γ⌉₊, tr.groups j ⊆ N' ∧ ((tr.groups j).card : ℝ) ≤ (N'.card : ℝ) / (2 * γ)) ∧
      (∀ j < ⌈4 * γ⌉₊, ∀ j' < ⌈4 * γ⌉₊, j ≠ j' → Disjoint (tr.groups j) (tr.groups j')) ∧
      (∀ i ∈ N', ∃ j < ⌈4 * γ⌉₊, i ∈ tr.groups j) ∧
      tr.jstar < ⌈4 * γ⌉₊ ∧
      (∀ j < ⌈4 * γ⌉₊, I.f (I.restrictAgents Ss (tr.groups j)) ≤ I.f (I.restrictAgents Ss (tr.groups tr.jstar))) ∧
      tr.out = alphaEq ((3 / 2) * maxOn αs Finset.univ) (tr.groups tr.jstar))

end EqualPay


