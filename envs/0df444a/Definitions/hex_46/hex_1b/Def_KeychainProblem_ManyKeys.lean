-- Prove2me | Definitions.hex_46.hex_1b.Def_KeychainProblem_ManyKeys
-- name    : KeychainProblem_ManyKeys
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:44:41.832618+00:00
-- url     : https://prove2.me/theorems/461bd619-cac4-5483-bbce-7dc00c3ebee7
-- title:
--   Many correct keys: independent acceptance events, dueling key pairs, per-round algorithms
-- statement:
--   The keychains arrive in a known order, the set $K^*$ of correct keys is random, and the reward is $\mathbf 1\{k_t\in K^*\}$.
--
--   1. **Independent events** (Appendix D.3): key $k$ is correct with probability $q_k$, independently. `manyReward` averages the policy's expected reward over the product prior.
--   2. **Dueling key pairs** (Appendix D.4): $n=2n'$ keys. In each pair $\{2i,2i+1\}$ (0-based; the paper's $\{2i-1,2i\}$) exactly one key is correct, the first with probability $p_i$, independently. `duelOPT` is the Bayes optimum over valid policies.
--   3. A **per-round decision procedure** is a polynomial-time map from (instance, history, current keychain) to the key to play or $\bot$. `DuelPerRoundApprox c A`: its deterministic policy is valid and has reward $\ge c\cdot\mathrm{OPT}$ on every valid instance.
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Appendix D.3 (pp. 30–32) and D.4 (p. 32)

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_12.hex_aa.Def_KeychainProblem_Policies

namespace KeychainProblem

/-!
# Many correct keys: independent acceptance events and dueling key pairs

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem*, arXiv:2509.06187v2,
Appendix D.3 (pp. 30–32) and D.4 (p. 32).

The keychains `C_1, …, C_m ⊆ [n]` arrive in a known order; there is a random set `K* ⊆ [n]` of
correct keys and the reward of round `t` is `1{k_t ∈ K*}` (the locksmith observes it).

**Formalization Note.**
* Policies, validity, exploitation (Definition 1) and `runReward` are those of the generic
  keychain model (`KPolicy`), with the set `K*` of correct keys.
* Independent acceptance events (Fact 3, D.3): key `k` opens the lock with probability `q_k`,
  independently; `indepProb q K = Π_{k ∈ K} q_k · Π_{k ∉ K} (1 − q_k)` and
  `manyReward C q π = Σ_{K ⊆ [n]} indepProb q K · runReward π K C []`.
* Dueling key pairs (D.4): `n = 2n'` keys; for each pair `i` exactly one of its two keys is
  correct, the first with probability `p_i`, independently over pairs. With 0-based keys, pair
  `i` is `{2i, 2i + 1}` (the paper's `{2i − 1, 2i}`); `x : Fin n' → Bool` says which key of each
  pair is correct (`true`: the first), `duelSet x` is `K*`, `duelProb p x` its probability.
  `duelReward`, `duelOPT` (supremum over valid policies; nonempty and bounded by `m`).
* The prior is succinct (`n'` numbers) while a policy has exponentially many histories, so an
  algorithm "computing a policy" is a polynomial-time per-round decision procedure: on the
  instance, the history and the current keychain it outputs the key to play (or `⊥`).
  `DuelPerRoundApprox c A`: `A` is such a procedure (polynomial time), its deterministic policy
  is valid, and its reward is at least `c · OPT` on every valid instance.
-/

/-- Probability of the set `K` of correct keys when key `k` is correct with probability `q_k`,
independently. -/
noncomputable def indepProb {n : ℕ} (q : Fin n → ℝ) (K : Finset (Fin n)) : ℝ :=
  ∏ k, (if k ∈ K then q k else 1 - q k)

/-- Expected reward with independent acceptance events. -/
noncomputable def manyReward {n : ℕ} (C : List (Finset (Fin n))) (q : Fin n → ℝ)
    (π : KPolicy n) : ℝ :=
  ∑ K : Finset (Fin n), indepProb q K * runReward π K C []

/-- The first key `2i` of pair `i` (the paper's `2i − 1`). -/
def pairFirst {n' : ℕ} (i : Fin n') : Fin (2 * n') :=
  ⟨2 * i.val, by omega⟩

/-- The second key `2i + 1` of pair `i` (the paper's `2i`). -/
def pairSecond {n' : ℕ} (i : Fin n') : Fin (2 * n') :=
  ⟨2 * i.val + 1, by omega⟩

/-- The set of correct keys when `x i` says whether the first key of pair `i` is correct. -/
def duelSet {n' : ℕ} (x : Fin n' → Bool) : Finset (Fin (2 * n')) :=
  Finset.univ.image (fun i => if x i then pairFirst i else pairSecond i)

/-- Probability of the outcome `x` (first key of pair `i` correct with probability `p_i`). -/
noncomputable def duelProb {n' : ℕ} (p : Fin n' → ℝ) (x : Fin n' → Bool) : ℝ :=
  ∏ i, (if x i then p i else 1 - p i)

/-- An explicitly given dueling-key-pairs instance `⟨n, {C_t}, {p_i}⟩` with `n = 2n'`. -/
structure DuelInstQ where
  n' : ℕ
  m : ℕ
  C : Fin m → Finset (Fin (2 * n'))
  p : Fin n' → ℚ

namespace DuelInstQ

/-- Validity: `p_i ∈ [0, 1]`. -/
def Valid (I : DuelInstQ) : Prop :=
  ∀ i, 0 ≤ I.p i ∧ I.p i ≤ 1

/-- Code of the instance. -/
def code (I : DuelInstQ) : Code :=
  .list [unary I.n', unary I.m, .list (List.ofFn (fun t => setCode (I.C t))), ratVecCode I.p]

end DuelInstQ

/-- Expected reward `E[Σ_t 1{k_t ∈ K*}]` with dueling key pairs. -/
noncomputable def duelReward (I : DuelInstQ) (π : KPolicy (2 * I.n')) : ℝ :=
  ∑ x : Fin I.n' → Bool, duelProb (fun i => (I.p i : ℝ)) x * runReward π (duelSet x) (List.ofFn I.C) []

/-- The Bayes optimal reward with dueling key pairs. -/
noncomputable def duelOPT (I : DuelInstQ) : ℝ :=
  sSup {r : ℝ | ∃ π : KPolicy (2 * I.n'), π.Valid ∧ duelReward I π = r}

/-- Code of a history. -/
def histCode {n : ℕ} (h : Hist n) : Code :=
  .list (h.map (fun e => .list [setCode e.1, optCode e.2.1, boolCode e.2.2]))

/-- `A` is a polynomial-time per-round decision procedure whose deterministic policy is a
`c`-approximation of the Bayes optimum on every valid dueling-key-pairs instance. -/
def DuelPerRoundApprox (c : ℝ) (A : List Bool → List Bool) : Prop :=
  PolyTime A ∧ ∀ I : DuelInstQ, I.Valid →
    ∃ act : Hist (2 * I.n') → Finset (Fin (2 * I.n')) → Option (Fin (2 * I.n')),
      (∀ h C, A (pairEnc I.code.enc (Code.list [histCode h, setCode C]).enc) =
          (optCode (act h C)).enc) ∧
      (∀ h C k, act h C = some k → k ∈ C) ∧
      c * duelOPT I ≤ duelReward I (fun h C => PMF.pure (act h C))

end KeychainProblem


