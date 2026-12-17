-- Prove2me | Definitions.hex_12.hex_aa.Def_KeychainProblem_Policies
-- name    : KeychainProblem_Policies
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:36:58.020151+00:00
-- url     : https://prove2.me/theorems/12aa1307-9953-53da-87db-ca638fdf6901
-- title:
--   Locksmith policies, expected reward and exploitative policies (Definition 1)
-- statement:
--   Keys are $[n]$ (`Fin n`) and $\bot$ is `none`. At each round the locksmith observes the keychain $C_t\subseteq[n]$, selects $k_t\in C_t\cup\{\bot\}$, observes whether $k_t$ is a correct key and earns $\mathbf 1\{k_t \text{ correct}\}$.
--
--   1. A **history** is the list of past (keychain, key, feedback) triples. A **policy** maps a history and the current keychain to a probability distribution over $[n]\cup\{\bot\}$; it is **valid** if it only selects keys of the current keychain, and **deterministic** if every distribution is a point mass.
--   2. For a set $K$ of correct keys and a remaining keychain sequence, `runReward` is the expected number of rounds with $k_t\in K$ (expectation over the policy's randomization).
--   3. **Definition 1 (exploitative).** Let $K^*_\tau$ be the keys identified as correct before round $\tau$ (tested with positive feedback). A policy is exploitative if, whenever $K^*_\tau\cap C_\tau\neq\emptyset$, it plays (with probability one) a key of $K^*_\tau\cap C_\tau$.
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Section 2 (p. 7), Definition 1 (p. 7), Protocol 1 (p. 9)

import Mathlib

namespace KeychainProblem

/-!
# Locksmith policies with a sequence of keychains: histories, rewards, exploitation

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem: On Minimizing the
Opportunity Cost of Uncertainty*, arXiv:2509.06187v2, Section 2 (p. 7), Protocol 1 (p. 9),
Definition 1 (p. 7), Appendix D.4 (p. 32).

At each round `t` the locksmith observes the keychain `C_t ⊆ [n]`, irrevocably selects a key
`k_t ∈ C_t ∪ {⊥}`, observes whether `k_t` is a correct key and receives reward `1{k_t correct}`.
The policy may depend on the whole history and may randomize.

**Formalization Note.**
* Keys are `Fin n`; `⊥` is `none : Option (Fin n)`. A keychain is a `Finset (Fin n)`.
* A history is the list of past rounds `(C_τ, k_τ, feedback_τ)`; a (behavioural, possibly
  randomized) policy maps the history and the current keychain to a distribution (`PMF`) over
  `Option (Fin n)`. Deterministic policies are those whose every distribution is a point mass.
  Every finite-support randomized policy of Section 2 / Protocol 1 is of this form (mixtures of
  deterministic policies give the same expected reward as their behavioural version, by
  Kuhn's theorem for this perfect-recall setting; we take behavioural policies as the class).
* `Valid π`: the policy only ever selects keys of the current keychain (or `⊥`).
* The set `K` of correct keys covers both settings: one correct key `k*` is `K = {k*}`
  (Sections 2–4); many correct keys (Appendix D) is a general `K`. The feedback of round `t` is
  `k_t ∈ K` and the reward is `1{k_t ∈ K}`.
* `runReward π K cs h` is the expected total reward collected on the remaining keychains `cs`
  from history `h`, the expectation being over the policy's randomization (the correct keys are
  fixed). A setting's expected reward `r(π)` averages it over the prior.
* Definition 1 (exploitative): with `K*_τ` the keys tested before round `τ` with positive
  feedback, whenever `K*_τ ∩ C_τ ≠ ∅` the policy plays (with probability one) a key of
  `K*_τ ∩ C_τ`.
-/

/-- A history: the past rounds as (keychain observed, key selected or `⊥`, feedback). -/
abbrev Hist (n : ℕ) : Type := List (Finset (Fin n) × Option (Fin n) × Bool)

/-- A (possibly randomized, history-dependent) locksmith policy: a distribution over
`Option (Fin n)` (`none` is `⊥`) for every history and current keychain. -/
abbrev KPolicy (n : ℕ) : Type := Hist n → Finset (Fin n) → PMF (Option (Fin n))

/-- A policy is valid if it only ever selects keys on the current keychain (or `⊥`). -/
def KPolicy.Valid {n : ℕ} (π : KPolicy n) : Prop :=
  ∀ (h : Hist n) (C : Finset (Fin n)) (k : Fin n), π h C (some k) ≠ 0 → k ∈ C

/-- A policy is deterministic if each of its distributions is a point mass. -/
def KPolicy.Deterministic {n : ℕ} (π : KPolicy n) : Prop :=
  ∀ (h : Hist n) (C : Finset (Fin n)), ∃ a : Option (Fin n), π h C = PMF.pure a

/-- `K*` of Definition 1: the keys identified as correct in the history (tested with positive
feedback). -/
def identified {n : ℕ} (h : Hist n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => ∃ C : Finset (Fin n), (C, some k, true) ∈ h)

/-- Definition 1 (exploitative policies): whenever an identified correct key is on the current
keychain, the policy plays (with probability one) an identified correct key of that keychain. -/
def KPolicy.Exploitative {n : ℕ} (π : KPolicy n) : Prop :=
  ∀ (h : Hist n) (C : Finset (Fin n)), (identified h ∩ C).Nonempty →
    ∀ a : Option (Fin n), π h C a ≠ 0 → ∃ k ∈ identified h ∩ C, a = some k

/-- Feedback of selecting `a` when the correct keys are `K`: `a` is a correct key. -/
def hit {n : ℕ} (K : Finset (Fin n)) (a : Option (Fin n)) : Bool :=
  match a with
  | none => false
  | some k => decide (k ∈ K)

/-- Expected total reward `E_π[Σ_t 1{k_t ∈ K}]` of policy `π` on the remaining keychains `cs`,
from history `h`, when the correct keys are `K` (expectation over the policy's randomization). -/
noncomputable def runReward {n : ℕ} (π : KPolicy n) (K : Finset (Fin n)) :
    List (Finset (Fin n)) → Hist n → ℝ
  | [], _ => 0
  | C :: cs, h =>
      ∑ a : Option (Fin n), (π h C a).toReal *
        ((if hit K a then 1 else 0) + runReward π K cs (h ++ [(C, a, hit K a)]))

end KeychainProblem


