-- Prove2me | Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios
-- name    : KeychainProblem_Scenarios
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:44:32.758604+00:00
-- url     : https://prove2.me/theorems/819202a2-5ea1-50ff-b20f-83d193c45b4b
-- title:
--   Probabilistic Scenarios: instances, Bayes optimum, information sets, Protocol 2, approximation algorithms, sampling
-- statement:
--   An instance $\langle n,S,p\rangle$ lists the support of the prior: scenarios $s$ (nonempty keychains $C_1(s),\dots,C_{m(s)}(s)\subseteq[n]$ and a correct key $k^*(s)$) with positive rational probabilities summing to $1$. Here $m=\max_s m(s)$.
--
--   1. $r(\pi)=\sum_s p_s\,\mathbb E_\pi\big[\sum_{t\le m(s)}\mathbf 1\{k_t=k^*(s)\}\big]$ (Protocol 1). $\mathrm{OPT}$ is its supremum over all valid policies.
--   2. **Information sets** $O$ are the nonempty prefixes $(C_1(s),\dots,C_t(s))$. **Protocol 2** executes $\sigma:O\to[n]\cup\{\bot\}$: once the correct key is identified it is played when on the keychain (else $\bot$); before that it plays $\sigma(o_t)$ when it lies on $C_t$, else $\bot$. An algorithm outputs a finite table of (information set, key) pairs.
--   3. **$(\alpha,\epsilon)$-approximation algorithm** (Section 1.5): polynomial time, and on every valid instance the executed output policy has $r\ge\alpha\cdot\mathrm{OPT}-\epsilon$.
--   4. **Black-box prior**: `sampleProb` is the probability under $N$ i.i.d. draws from $p$. The sampling algorithm's input holds $n,m,|S|,|O|,\lceil1/\epsilon\rceil,\lceil1/\delta\rceil$ in unary and the sampled scenarios (without their probabilities).
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Section 3 and Protocol 1 (p. 9), pp. 10–12, Section 1.5 (p. 6), Section 3.3.2 and Algorithm 2 (pp. 15, 38)

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_12.hex_aa.Def_KeychainProblem_Policies

namespace KeychainProblem

/-!
# The Keychain Problem with Probabilistic Scenarios

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem*, arXiv:2509.06187v2,
Section 3 and Protocol 1 (p. 9), information sets and Protocol 2 (pp. 10–12), approximation
guarantees (Section 1.5, p. 6), black-box prior access and Algorithm 2 (pp. 15, 38).

A scenario `s` has `m(s)` rounds, nonempty keychains `C_1(s), …, C_{m(s)}(s) ⊆ [n]` and a
correct key `k*(s)`; the prior `p ∈ Δ(S)` is given explicitly by its finite support `S`. The
locksmith sees the keychains of the drawn scenario round by round (Protocol 1).

**Formalization Note.**
* An instance (`ScenInst`) is a list of (scenario, probability) pairs with rational
  probabilities: positive, summing to `1`, every keychain nonempty (`Valid`). `|S|` is the
  length of the list and `m = max_s m(s)` (`maxRounds`).
* `scenReward I π = Σ_s p_s · runReward π {k*(s)} (C(s)) []` is `r(π)` of Protocol 1 for any
  (history-dependent, randomized) policy; `scenOPT` is its supremum over all valid policies
  (nonempty: always `⊥`; bounded by `m`).
* Information sets (p. 11) are the nonempty prefixes `(C_1(s), …, C_t(s))`, `t ≤ m(s)`
  (`infoSets`). A deterministic exploitative policy in the paper's representation is a map
  `σ : O → [n] ∪ {⊥}`; `protocol2 σ` is its implementation by Protocol 2 (p. 11): once the
  correct key is identified it is played whenever it lies on the keychain (else `⊥`); before
  that the policy plays `σ(o_t)` if it lies on `C_t`, else `⊥`. The reward of an algorithm's
  output is always the reward of this executed policy.
* An algorithm's output is a finite table `L` of (information set, key or `⊥`) pairs; the
  policy it denotes (`tablePolicy L`) reads the first entry for an information set and plays
  `⊥` on information sets absent from the table.
* `ScenApproxAlg α ϵ A` (Section 1.5): `A` is a polynomial-time algorithm that on every valid
  instance outputs (the code of) a policy with `r ≥ α · OPT − ϵ`.
* Black-box prior (Section 3.3.2, Algorithm 2): `sampleProb I N P` is the probability that `N`
  i.i.d. draws from `p` (indices into the support list) satisfy `P`. A sample is shown to the
  algorithm as its scenario (keychains and correct key), without its probability; the
  algorithm's input (`blackBoxInput`) also carries `n`, `m`, `|S|`, `|O|`, `⌈1/ϵ⌉` and `⌈1/δ⌉`
  in unary (Algorithm 2 uses `|O|` to choose its sample size; the time bound of Proposition 3 is
  polynomial in `ϵ⁻¹, δ⁻¹, n, m, |S|`).
-/

/-- A scenario: its keychain sequence `C_1(s), …, C_{m(s)}(s)` and its correct key `k*(s)`. -/
structure Scenario (n : ℕ) where
  chains : List (Finset (Fin n))
  key : Fin n

/-- An explicitly given Probabilistic Scenarios instance `⟨n, S, p⟩`: the support of the prior
as a list of (scenario, probability) pairs. -/
structure ScenInst where
  n : ℕ
  S : List (Scenario n × ℚ)

namespace ScenInst

/-- Validity: positive probabilities summing to `1`, nonempty keychains. -/
def Valid (I : ScenInst) : Prop :=
  (∀ e ∈ I.S, 0 < e.2) ∧ (I.S.map Prod.snd).sum = 1 ∧
    ∀ e ∈ I.S, ∀ C ∈ e.1.chains, C.Nonempty

/-- `m = max_s m(s)`, the maximum number of rounds of a scenario. -/
def maxRounds (I : ScenInst) : ℕ :=
  (I.S.map (fun e => e.1.chains.length)).foldr max 0

/-- The information sets `O`: the nonempty prefixes `(C_1(s), …, C_t(s))`, `1 ≤ t ≤ m(s)`. -/
def infoSets (I : ScenInst) : Finset (List (Finset (Fin I.n))) :=
  (I.S.flatMap (fun e =>
    (List.range e.1.chains.length).map (fun t => e.1.chains.take (t + 1)))).toFinset

/-- Code of a scenario (keychains as bit vectors, then the correct key). -/
def scenarioCode {n : ℕ} (s : Scenario n) : Code :=
  .list [.list (s.chains.map setCode), .nat s.key.val]

/-- Code of the instance: `n` in unary, then every (scenario, probability) pair. -/
def code (I : ScenInst) : Code :=
  .list [unary I.n, .list (I.S.map (fun e => .list [scenarioCode e.1, .rat e.2]))]

end ScenInst

/-- Expected reward `r(π) = E_{s ∼ p, π}[Σ_{t ≤ m(s)} 1{k_t = k*(s)}]` (Protocol 1). -/
noncomputable def scenReward (I : ScenInst) (π : KPolicy I.n) : ℝ :=
  (I.S.map (fun e => (e.2 : ℝ) * runReward π {e.1.key} e.1.chains [])).sum

/-- The Bayes optimal reward `OPT`: supremum of `r(π)` over all valid policies. -/
noncomputable def scenOPT (I : ScenInst) : ℝ :=
  sSup {r : ℝ | ∃ π : KPolicy I.n, π.Valid ∧ scenReward I π = r}

/-- Protocol 2 (p. 11): the implementation of an information-set policy `σ : O → [n] ∪ {⊥}`.
The information set of round `t` is the list of keychains observed so far, the current one
included. -/
noncomputable def protocol2 {n : ℕ} (σ : List (Finset (Fin n)) → Option (Fin n)) :
    KPolicy n :=
  fun h C =>
    if (identified h).Nonempty then
      (if hC : (identified h ∩ C).Nonempty then PMF.pure (some ((identified h ∩ C).min' hC))
       else PMF.pure none)
    else
      match σ (h.map (fun e => e.1) ++ [C]) with
      | some k => if k ∈ C then PMF.pure (some k) else PMF.pure none
      | none => PMF.pure none

/-- The information-set policy denoted by a finite table of (information set, key or `⊥`) pairs:
the first entry for `o`, and `⊥` when `o` is absent. -/
def tablePolicy {n : ℕ} (L : List (List (Finset (Fin n)) × Option (Fin n)))
    (o : List (Finset (Fin n))) : Option (Fin n) :=
  match L.find? (fun e => decide (e.1 = o)) with
  | some e => e.2
  | none => none

/-- Code of a policy table. -/
def tableCode {n : ℕ} (L : List (List (Finset (Fin n)) × Option (Fin n))) : Code :=
  .list (L.map (fun e => .list [.list (e.1.map setCode), optCode e.2]))

/-- Section 1.5: `A` is a polynomial-time `(α, ϵ)`-approximation algorithm for the Probabilistic
Scenarios problem: on every valid instance it outputs a policy table whose executed policy has
reward at least `α · OPT − ϵ`. -/
def ScenApproxAlg (α ϵ : ℝ) (A : List Bool → List Bool) : Prop :=
  PolyTime A ∧ ∀ I : ScenInst, I.Valid →
    ∃ L : List (List (Finset (Fin I.n)) × Option (Fin I.n)),
      A I.code.enc = (tableCode L).enc ∧
        α * scenOPT I - ϵ ≤ scenReward I (protocol2 (tablePolicy L))

/-- Probability that `N` i.i.d. draws from the prior (as indices into the support list) satisfy
`P`. -/
noncomputable def sampleProb (I : ScenInst) (N : ℕ) (P : (Fin N → Fin I.S.length) → Prop) : ℝ :=
  by
    classical
    exact ∑ ω : Fin N → Fin I.S.length,
      (∏ i, ((I.S.get (ω i)).2 : ℝ)) * (if P ω then 1 else 0)

/-- Code of a sequence of sampled scenarios (keychains and correct keys, no probabilities). -/
def samplesCode (I : ScenInst) {N : ℕ} (ω : Fin N → Fin I.S.length) : Code :=
  .list (List.ofFn (fun i => ScenInst.scenarioCode (I.S.get (ω i)).1))

/-- The input of a black-box (sample-based) algorithm: `n`, `m`, `|S|`, `|O|`, `⌈1/ϵ⌉`, `⌈1/δ⌉`
in unary, paired with the codes of the sampled scenarios. -/
noncomputable def blackBoxInput (I : ScenInst) (ϵ δ : ℝ) {N : ℕ} (ω : Fin N → Fin I.S.length) :
    List Bool :=
  pairEnc (Code.list [unary I.n, unary I.maxRounds, unary I.S.length, unary I.infoSets.card,
    unary ⌈1 / ϵ⌉₊, unary ⌈1 / δ⌉₊]).enc (samplesCode I ω).enc

end KeychainProblem


