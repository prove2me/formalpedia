-- Prove2me | Definitions.hex_2c.hex_da.Def_KeychainProblem_Basic
-- name    : KeychainProblem_Basic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:44:15.84557+00:00
-- url     : https://prove2.me/theorems/2cdae68e-eaa9-53d0-b6b0-c24fc2984b9d
-- title:
--   Basic Keychain Problem, Bayes optimum, and weighted bipartite matching
-- statement:
--   **Basic Keychain Problem** $\langle n,\{C_t\}_{t=1}^m,p\rangle$: keychains $C_1,\dots,C_m\subseteq[n]$ in a known order and a prior $p\in\Delta([n])$ of the single correct key $k^*$.
--
--   1. $r(\pi)=\mathbb E_{k^*\sim p,\pi}\big[\sum_t\mathbf 1\{k_t=k^*\}\big]$ and $\mathrm{OPT}$ is the supremum of $r(\pi)$ over all valid (history-dependent, randomized) policies (a nonempty set bounded by $m$).
--   2. A **weighted bipartite graph** has left nodes $[a]$, right nodes $[b]$, edges $E$ and rational weights; a **matching** has at most one edge at every node; `maxMatching` is the largest matching weight.
--   3. For an explicit instance (rational prior), `toBip` is the graph of Proposition 1: keys on the left, keychains on the right, an edge $(k,t)$ iff $k\in C_t$, of weight $r_{k,t}=p_k\sum_{\tau\ge t}\mathbf 1\{k\in C_\tau\}$.
--   4. `firstTestPolicy` $\pi$ for $\pi:[m]\to[n]\cup\{\bot\}$: once the correct key is identified it is played whenever it is on the keychain (else $\bot$); before that round $t$ plays $\pi(t)$ if it lies on $C_t$, else $\bot$.
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Section 2 (p. 7), Section 2.1 (p. 8), Appendix D.2 (pp. 29–30)

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_12.hex_aa.Def_KeychainProblem_Policies

namespace KeychainProblem

/-!
# The basic Keychain Problem (known keychain order, one correct key) and bipartite matching

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem*, arXiv:2509.06187v2,
Section 2 (p. 7), Section 2.1 and Appendix D.2 (pp. 8, 29–30).

The instance is `⟨n, {C_t}_{t=1}^m, p⟩`: keys `[n]`, keychains `C_1, …, C_m ⊆ [n]` in a known
order, and a prior `p ∈ Δ([n])` of the single correct key `k*`. The reward of a policy is
`r(π) = E_{p,π}[Σ_t 1{k_t = k*}]`; `OPT` is the Bayes optimal reward over all policies.

**Formalization Note.**
* Keys `Fin n`, rounds `Fin m` (the paper's `1, …, m` shifted to `0, …, m − 1`); keychains are
  a list (`basicReward`) or `Fin m → Finset (Fin n)` (the explicit instances).
* `basicReward C p π = Σ_k p_k · runReward π {k} C []`: the correct key `k* = k` with
  probability `p_k`, then the policy's own randomization.
* `basicOPT` is the supremum of `r(π)` over all valid policies (history-dependent, randomized).
  The set is nonempty (the policy always playing `⊥`) and bounded by `m` (one unit per round),
  so the supremum is finite; Observation 1 shows it is attained.
* A maximum weight bipartite matching instance (`BipInst`) has left nodes `Fin a`, right nodes
  `Fin b`, an edge relation `E` and rational edge weights `w`; a matching is a set of edges with
  at most one edge at every node. `maxMatching` is the largest weight of a matching (a finite,
  nonempty set: the empty matching).
* `BasicInstQ` is an explicitly given instance: the prior has rational entries (an algorithm's
  input is a finite string). `BasicInstQ.toBip` is the bipartite graph of Proposition 1's proof:
  left nodes the keys, right nodes the keychains, an edge `(k, t)` iff `k ∈ C_t`, weight
  `r_{k,t} = p_k · Σ_{τ ≥ t} 1{k ∈ C_τ}` (Appendix D.2, p. 29).
* `firstTestPolicy π` is the deterministic exploitative policy encoded by an assignment
  `π : [m] → [n] ∪ {⊥}` of keys tested for the first time (Section 2.1, p. 8): once a correct
  key is identified it is played whenever it is on the keychain (otherwise `⊥`, as in
  Protocol 2); before that, round `t` plays `π(t)` if it is on `C_t`, otherwise `⊥`.
-/

/-- `p` is a probability vector on `Fin n` (an element of `Δ([n])`). -/
def IsProbVec {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1

/-- Expected reward `r(π) = E_{k* ∼ p, π}[Σ_t 1{k_t = k*}]` of the basic Keychain Problem with the
known keychain sequence `C` and prior `p`. -/
noncomputable def basicReward {n : ℕ} (C : List (Finset (Fin n))) (p : Fin n → ℝ)
    (π : KPolicy n) : ℝ :=
  ∑ k, p k * runReward π {k} C []

/-- The Bayes optimal reward: supremum of `r(π)` over all valid policies. -/
noncomputable def basicOPT {n : ℕ} (C : List (Finset (Fin n))) (p : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ π : KPolicy n, π.Valid ∧ basicReward C p π = r}

/-- A weighted bipartite graph: left nodes `Fin a`, right nodes `Fin b`, edges `E`, rational
weights `w`. -/
structure BipInst where
  a : ℕ
  b : ℕ
  E : Fin a → Fin b → Bool
  w : Fin a → Fin b → ℚ

namespace BipInst

/-- `M` is a matching: a set of edges with at most one edge at every left and every right
node. -/
def IsMatching (G : BipInst) (M : Finset (Fin G.a × Fin G.b)) : Prop :=
  (∀ e ∈ M, G.E e.1 e.2 = true) ∧
    (∀ i, (M.filter (fun e => e.1 = i)).card ≤ 1) ∧
    (∀ j, (M.filter (fun e => e.2 = j)).card ≤ 1)

/-- Weight `w(M) = Σ_{(i,j) ∈ M} w_{i,j}`. -/
def weight (G : BipInst) (M : Finset (Fin G.a × Fin G.b)) : ℝ :=
  ∑ e ∈ M, (G.w e.1 e.2 : ℝ)

/-- Maximum weight of a matching. -/
noncomputable def maxMatching (G : BipInst) : ℝ :=
  sSup {r : ℝ | ∃ M, G.IsMatching M ∧ G.weight M = r}

/-- Code of a weighted bipartite graph. -/
def code (G : BipInst) : Code :=
  .list [unary G.a, unary G.b, boolMatCode G.E, ratMatCode G.w]

end BipInst

/-- Code of a set of edges `M ⊆ Fin a × Fin b`, as its `a × b` incidence matrix. -/
def edgeSetCode {a b : ℕ} (M : Finset (Fin a × Fin b)) : Code :=
  boolMatCode (fun i j => decide ((i, j) ∈ M))

/-- An explicitly given basic instance: `n` keys, `m` keychains in a known order, rational
prior `p`. -/
structure BasicInstQ where
  n : ℕ
  m : ℕ
  C : Fin m → Finset (Fin n)
  p : Fin n → ℚ

namespace BasicInstQ

/-- The keychain sequence. -/
def chains (I : BasicInstQ) : List (Finset (Fin I.n)) :=
  List.ofFn I.C

/-- The prior as a real vector. -/
def prior (I : BasicInstQ) : Fin I.n → ℝ :=
  fun k => (I.p k : ℝ)

/-- The instance is valid: `p ∈ Δ([n])`. -/
def Valid (I : BasicInstQ) : Prop :=
  IsProbVec I.prior

/-- Code of the instance (`n`, `m` in unary, keychains as bit vectors, the prior). -/
def code (I : BasicInstQ) : Code :=
  .list [unary I.n, unary I.m, .list (List.ofFn (fun t => setCode (I.C t))), ratVecCode I.p]

/-- `Σ_{τ ≥ t} 1{k ∈ C_τ}`: the number of keychains on or after round `t` containing `k`. -/
def futureCount (I : BasicInstQ) (k : Fin I.n) (t : Fin I.m) : ℕ :=
  (Finset.univ.filter (fun τ : Fin I.m => t ≤ τ ∧ k ∈ I.C τ)).card

/-- The bipartite graph of Proposition 1 (Appendix D.2, pp. 29–30): keys on the left, keychains
on the right, an edge `(k, t)` iff `k ∈ C_t`, of weight `r_{k,t} = p_k · Σ_{τ ≥ t} 1{k ∈ C_τ}`. -/
def toBip (I : BasicInstQ) : BipInst where
  a := I.n
  b := I.m
  E := fun k t => decide (k ∈ I.C t)
  w := fun k t => if k ∈ I.C t then I.p k * (I.futureCount k t : ℚ) else 0

end BasicInstQ

/-- The deterministic exploitative policy encoded by `π : [m] → [n] ∪ {⊥}` (the key tested for
the first time on each keychain, Section 2.1): once a correct key is identified, play it when it
is on the current keychain and `⊥` otherwise; before that, at round `t`, play `π(t)` if it lies
on the keychain, else `⊥`. -/
noncomputable def firstTestPolicy {n m : ℕ} (π : Fin m → Option (Fin n)) : KPolicy n :=
  fun h C =>
    if (identified h).Nonempty then
      (if hC : (identified h ∩ C).Nonempty then PMF.pure (some ((identified h ∩ C).min' hC))
       else PMF.pure none)
    else if ht : h.length < m then
      match π ⟨h.length, ht⟩ with
      | some k => if k ∈ C then PMF.pure (some k) else PMF.pure none
      | none => PMF.pure none
    else PMF.pure none

/-- Code of an assignment `π : Fin m → Option (Fin n)`. -/
def assignCode {n m : ℕ} (π : Fin m → Option (Fin n)) : Code :=
  .list (List.ofFn (fun t => optCode (π t)))

end KeychainProblem


