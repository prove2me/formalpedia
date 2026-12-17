-- Prove2me | Definitions.hex_38.hex_3f.Def_MmsApsXos_Algorithm3
-- name    : MmsApsXos_Algorithm3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:28.569356+00:00
-- url     : https://prove2.me/theorems/383f8b21-8e14-5446-9cf4-abaee3bc5b6a
-- title:
--   Algorithm 3 with Filtering (Algorithm 4): the law of a run, and Definition C.1
-- statement:
--   **State** at the beginning of iteration $k$: active agents $A_k$, filtrations $S^k_i\subseteq S_i$ of each agent's support sets, and bundles $Q_h$. $\beta^k_i=\sum_{S_i}\lambda_i(S_i)v_i(S^k_i)$.
--
--   **Lemma B.1 distribution** (p. 34): each support set whose remaining part is in class $2\alpha$ contributes that part with weight $\lambda(S)$; class $3\alpha$ its three Lemma A.3 sub-bundles with weight $\lambda(S)/2$ each; class $1$ its two sub-bundles with weight $\lambda(S)$ each; weights are normalized by their total $\Lambda$.
--
--   **Definition B.2:** $\Delta(B,j)=\sum_{S_j}\lambda_j(S_j)v_j(B\cap S_j)$, $\Delta_i(B)=\sum_{j\ne i}\Delta(B,j)$; $S_i$ is dangerous if $\Delta_i(S_i)>D$.
--
--   **Algorithm 3** (p. 36), threshold $a$, parameters $c,D>0$: initially every dangerous set is emptied and all agents are active. At iteration $k$, pick an active agent $i_k$ with the largest $\beta^k$, draw $B$ from its Lemma B.1 distribution, set $Q_{i_k}=B$, remove $B$ from the bundles of the agents allocated earlier, deactivate $i_k$, and filter every remaining active agent $j$ by **Algorithm 4**: sort $j$'s sets by $v_{i_k}(B\cap S^k_j)$ decreasing, take the largest $T$ with $\sum_{t\le T}\lambda_j(S_{j,t})v_j(B\cap S^k_{j,t})\le c$, and remove $B$ from the first $T$ sets only.
--
--   **Law:** the trajectory of the $n$ iterations is a random variable whose law is built from the per-step distributions; all sets of trajectories are events.
--
--   **Definition C.1:** $p_{i_k}$ is the largest probability, over items $e$, that the drawn bundle contains $e$; $\tilde\gamma^1_j=\beta^1_j$, $\tilde\gamma^{k+1}_j=(1-p_{i_k})\tilde\gamma^k_j$; $X_k=\tilde\gamma^k_j-\beta^k_j$ and $F_k=\sigma(X_1,\dots,X_k)$.
--
--   **Formalization Note** Ties in the pick, the Lemma A.3 sub-bundles and the order of Algorithm 4's sort are not fixed by the paper; they are supplied as functions of the current state, and a theorem quantifies over every choice that follows the algorithm (the pick maximizes $\beta$, sub-bundles are Lemma A.3's whenever they exist, the sort is by the stated key). When $\beta^k_{i_k}<a$ the paper's Lemma B.1 does not apply (the run fails) and the agent receives $\emptyset$. The same step, with observers whose sets lose allocated items outright, is reused for Algorithm 5.
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Lemma B.1, Definitions B.1, B.2, C.1, Algorithms 3–4, pp. 33–36, 41

import Mathlib
import Definitions.hex_b7.hex_af.Def_MmsApsXos_NormalForm

namespace MmsApsXos

/-!
# Algorithm 3 (different valuations) with Filtering (Algorithm 4): the law of a run

Feige and Grinberg, *On MMS, APS and XOS*, arXiv:2605.08859v1: Definition B.1 (p. 33),
Lemma B.1 and its distribution `µ^k_i` (pp. 33–34), Definition B.2 (`∆`, dangerous bundles,
pp. 35–36), Algorithms 3 and 4 (p. 36), Definition C.1 (`p_{i_k}`, `γ̃^k_j`, p. 41).

**Formalization Note.**
* State at the beginning of an iteration (`AState`): the active agents `A_k`, the filtrations
  (`filt i S` is what remains `S^k_i ⊆ S` of agent `i`'s support set `S`) and the current
  bundles `Q_h`. `AState.beta` is `β^k_i = ∑_S λ_i(S)·v_i(S^k_i)`.
* Lemma B.1's distribution (`lemmaB1Dist`) is the construction in its proof (p. 34): every
  support set whose remaining part `T` is in class `2α` contributes `T` with weight `λ(S)`, class
  `3α` its three Lemma A.3 sub-bundles with weight `λ(S)/2` each, class `1` its two sub-bundles
  with weight `λ(S)` each, and the weights are normalized by their total `Λ`. Sub-bundles are a
  choice (`split`). If all weights vanish the distribution is the point mass at `∅`.
* Algorithm 3 picks an agent `i_k ∈ A_k` with the largest `β^k`; ties, the Lemma A.3 sub-bundles
  and the order of Algorithm 4's sort are not fixed by the paper, so they are supplied by
  `AChoices` (functions of the current state) and a theorem quantifies over every choice that
  meets `AChoices.Valid`. When `β^k_{i_k}` is below the threshold `a` the paper's Lemma B.1 does
  not apply (the run fails); the agent then receives `∅`.
* The step `engineStep` is shared with Algorithm 5: the agents in `obs` (Algorithm 5's `U2`)
  lose the allocated items from every set outright; for Algorithm 3 `obs = ∅`. Inactive agents
  `h` lose the items of the new bundle (`Q_h := Q_h \ B`); agents that are active after the
  iteration are filtered by Algorithm 4 with parameter `c`.
* Algorithm 4 (`filtering`): sort the support sets of agent `j` (the order `ord` is a choice that
  must be sorted by `v_i(B ∩ S^k_j)` decreasing), take the largest `T ≤ |ord|` whose prefix cost
  `∑_{t ≤ T} λ_j(S_t)·v_j(B ∩ S^k_{j,t})` is at most `c`, and remove `B` from the first `T`
  sets only.
* The law of a run of `k` iterations is a `PMF` over trajectories `Fin (k+1) → AState`
  (`engineTraj`), the state after `t` iterations at index `t`, built from the per-step
  distributions; `Traj n m` is the trajectory space of a full run of Algorithm 3 on `n` agents
  with the discrete σ-algebra, and `alg3Measure` its probability measure.
* Definition C.1: `pk` is the smallest `p` with `µ^k_{i_k}(e) ≤ p` for every item, i.e. the
  maximum over items of the probability that the sampled bundle contains `e` (`0` if `m = 0`, a
  real supremum over the finite type `Fin m`); `gammaTilde` is `γ̃^k_j` (paper indices from
  `k = 1`, `γ̃^1_j = β^1_j`) and `alg3X` is `X_k = γ̃^k_j − β^k_j`.
-/

open Finset

/-- The state of Algorithms 3 and 5 at the beginning of an iteration. -/
structure AState (n m : ℕ) where
  /-- The active agents `A_k`. -/
  active : Finset (Fin n)
  /-- `filt i S`: the items `S^k_i` remaining in agent `i`'s set `S`. -/
  filt : Fin n → Finset (Fin m) → Finset (Fin m)
  /-- `bundle h`: the current bundle `Q_h`. -/
  bundle : Fin n → Finset (Fin m)

/-- The remaining value `β^k_i = ∑_S λ_i(S)·v_i(S^k_i)` (Definition B.1). -/
noncomputable def AState.beta {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (s : AState n m) (i : Fin n) : ℝ :=
  remVal (v i) (lam i) (s.filt i)

/-- The (unnormalized) weight of the set `B` in Lemma B.1's distribution for the filtration `F`
(p. 34): `λ(S)` for the remaining part of a class-`2α` set, `λ(S)/2` per Lemma A.3 sub-bundle of
a class-`3α` set, `λ(S)` per sub-bundle of a class-`1` set. -/
noncomputable def b1Weight {m : ℕ} (v : Finset (Fin m) → ℝ) (lam : Finset (Fin m) → ℝ) (a : ℝ)
    (F : Finset (Fin m) → Finset (Fin m)) (split : Finset (Fin m) → List (Finset (Fin m)))
    (B : Finset (Fin m)) : ℝ :=
  ∑ S, if 0 < lam S then
      (if a ≤ v (F S) ∧ v (F S) < 2 * a then (if B = F S then lam S else 0)
       else if 2 * a ≤ v (F S) ∧ v (F S) < 3 * a then lam S / 2 * ((split S).count B : ℝ)
       else if 3 * a ≤ v (F S) then lam S * ((split S).count B : ℝ)
       else 0)
    else 0

/-- The distribution `µ` of Lemma B.1 (pp. 33–34): `b1Weight` normalized by its total `Λ`
(the point mass at `∅` when `Λ = 0`). -/
noncomputable def lemmaB1Dist {m : ℕ} (v : Finset (Fin m) → ℝ) (lam : Finset (Fin m) → ℝ)
    (a : ℝ) (F : Finset (Fin m) → Finset (Fin m))
    (split : Finset (Fin m) → List (Finset (Fin m))) : PMF (Finset (Fin m)) :=
  let w : Finset (Fin m) → ENNReal := fun B => ENNReal.ofReal (b1Weight v lam a F split B)
  if h : ∑ B, w B ≠ 0 then
    PMF.normalize w (by rwa [tsum_fintype])
      (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.2 (fun _ _ => ENNReal.ofReal_ne_top))
  else PMF.pure ∅

/-- `∆(B, j) = ∑_{S_j} λ_j(S_j)·v_j(B ∩ S_j)` (Definition B.2, p. 35). -/
noncomputable def damage {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (B : Finset (Fin m)) (j : Fin n) : ℝ :=
  ∑ S, lam j S * v j (B ∩ S)

/-- `∆_i(B) = ∑_{j ∈ pool, j ≠ i} ∆(B, j)` (Definition B.2; `pool = [n]` in Algorithm 3). -/
noncomputable def damageExcept {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (pool : Finset (Fin n)) (i : Fin n)
    (B : Finset (Fin m)) : ℝ :=
  ∑ j ∈ pool.erase i, damage v lam B j

open Classical in
/-- Algorithm 4 (Filtering, p. 36) for agent `j` after bundle `B` was allocated: with the
support sets sorted as `ord`, remove `B` from the first `T` sets, `T ≤ |ord|` the largest number
with `∑_{t ≤ T} λ_j(S_t)·v_j(B ∩ S^k_{j,t}) ≤ c`. -/
noncomputable def filtering {m : ℕ} (vj : Finset (Fin m) → ℝ) (lamj : Finset (Fin m) → ℝ)
    (B : Finset (Fin m)) (Fj : Finset (Fin m) → Finset (Fin m)) (c : ℝ)
    (ord : List (Finset (Fin m))) : Finset (Fin m) → Finset (Fin m) :=
  let cost : ℕ → ℝ := fun t => ((ord.take t).map (fun S => lamj S * vj (B ∩ Fj S))).sum
  let T := Nat.findGreatest (fun t => cost t ≤ c) ord.length
  fun S => if S ∈ ord.take T then Fj S \ B else Fj S

/-- The choices the paper leaves open, as functions of the current state: the picked agent, the
Lemma A.3 sub-bundles of each agent's sets, and Algorithm 4's sort order of agent `j`'s sets for
an allocated bundle `B`. -/
structure AChoices (n m : ℕ) where
  /-- The agent `i_k` picked in a state. -/
  pick : AState n m → Fin n
  /-- `split s i S`: the Lemma A.3 sub-bundles of agent `i`'s remaining set `S^k_i`. -/
  split : AState n m → Fin n → Finset (Fin m) → List (Finset (Fin m))
  /-- `order s j B`: Algorithm 4's sorted list of agent `j`'s support sets. -/
  order : AState n m → Fin n → Finset (Fin m) → List (Finset (Fin m))

/-- The choices follow Algorithms 3 and 4 at threshold `a`: the picked agent is active with the
largest `β^k` (line 8); sub-bundles are those of Lemma A.3 whenever such exist; Algorithm 4's
order lists agent `j`'s support sets once each, by `v_{i_k}(B ∩ S^k_j)` non-increasing. -/
def AChoices.Valid {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a : ℝ) (ch : AChoices n m) : Prop :=
  (∀ s : AState n m, s.active.Nonempty →
      ch.pick s ∈ s.active ∧ ∀ j ∈ s.active, s.beta v lam j ≤ s.beta v lam (ch.pick s)) ∧
  (∀ (s : AState n m) (i : Fin n),
      IsValidSplit (v i) a (lam i) (s.filt i) (ch.split s i)) ∧
  (∀ (s : AState n m) (j : Fin n) (B : Finset (Fin m)),
      (ch.order s j B).Nodup ∧ (∀ S, S ∈ ch.order s j B ↔ 0 < lam j S) ∧
      (ch.order s j B).Pairwise
        (fun S T => v (ch.pick s) (B ∩ s.filt j T) ≤ v (ch.pick s) (B ∩ s.filt j S)))

/-- The distribution `µ^k_{i_k}` the picked agent's bundle is drawn from (Algorithm 3 lines 9–10):
Lemma B.1's distribution when `β^k_{i_k} ≥ a`, otherwise (the paper's run fails) the point mass
at `∅`. -/
noncomputable def engineDist {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a : ℝ) (ch : AChoices n m) (s : AState n m) :
    PMF (Finset (Fin m)) :=
  if a ≤ s.beta v lam (ch.pick s) then
    lemmaB1Dist (v (ch.pick s)) (lam (ch.pick s)) a (s.filt (ch.pick s)) (ch.split s (ch.pick s))
  else PMF.pure ∅

/-- The state after the iteration in which `i = ch.pick s` receives `B` (Algorithm 3 lines
10–15; Algorithm 5 lines 15–23 with observers `obs = U2`). -/
noncomputable def engineUpdate {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (c : ℝ) (obs : Finset (Fin n)) (ch : AChoices n m)
    (s : AState n m) (B : Finset (Fin m)) : AState n m :=
  { active := s.active.erase (ch.pick s)
    bundle := fun h => if h = ch.pick s then B else if h ∈ s.active then s.bundle h
      else s.bundle h \ B
    filt := fun j => if j ∈ s.active.erase (ch.pick s) then
        filtering (v j) (lam j) B (s.filt j) c (ch.order s j B)
      else if j ∈ obs then (fun S => s.filt j S \ B) else s.filt j }

/-- One iteration of Algorithm 3 (Algorithm 5 when `obs = U2`) as a probability distribution on
the next state; nothing changes once no agent is active. -/
noncomputable def engineStep {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a c : ℝ) (obs : Finset (Fin n)) (ch : AChoices n m)
    (s : AState n m) : PMF (AState n m) :=
  if s.active.Nonempty then (engineDist v lam a ch s).map (engineUpdate v lam c obs ch s)
  else PMF.pure s

/-- The law of the trajectory of `k` iterations from `init`: index `t` of a trajectory is the
state after `t` iterations, i.e. at the beginning of iteration `t + 1`. -/
noncomputable def engineTraj {S : Type} (step : S → PMF S) (init : S) :
    (k : ℕ) → PMF (Fin (k + 1) → S)
  | 0 => PMF.pure (fun _ => init)
  | k + 1 => (engineTraj step init k).bind
      (fun h => (step (h (Fin.last k))).map (fun s => Fin.snoc (α := fun _ => S) h s))

/-- The state of a trajectory after `t` iterations (the last state for `t ≥ k`). -/
def trajAt {S : Type} {k : ℕ} (ω : Fin (k + 1) → S) (t : ℕ) : S :=
  ω ⟨min t k, by omega⟩

/-- Algorithm 3 lines 3–5: the initial filtered partitions, the dangerous sets
(`∆_i(S) > D`) emptied; all agents active, all bundles empty. -/
noncomputable def alg3Init {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (D : ℝ) : AState n m :=
  { active := Finset.univ
    filt := fun i S => if D < damageExcept v lam Finset.univ i S then ∅ else S
    bundle := fun _ => ∅ }

/-- Trajectories of a full run of Algorithm 3 on `n` agents (`n` iterations). -/
def Traj (n m : ℕ) : Type := Fin (n + 1) → AState n m

/-- All sets of trajectories are events (discrete σ-algebra). -/
instance (n m : ℕ) : MeasurableSpace (Traj n m) := ⊤

/-- The law of a run of Algorithm 3 with threshold `a`, parameters `c, D` and choices `ch`. -/
noncomputable def alg3Law {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a c D : ℝ) (ch : AChoices n m) : PMF (Traj n m) :=
  engineTraj (engineStep v lam a c ∅ ch) (alg3Init v lam D) n

/-- The probability measure of a run of Algorithm 3. -/
noncomputable def alg3Measure {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a c D : ℝ) (ch : AChoices n m) :
    MeasureTheory.Measure (Traj n m) :=
  (alg3Law v lam a c D ch).toMeasure

/-- `p_{i_k}` (Definition C.1, p. 41) at a state: the largest probability, over items `e`, that
the bundle drawn for the picked agent contains `e` (`0` when no agent is active). -/
noncomputable def pk {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a : ℝ) (ch : AChoices n m) (s : AState n m) : ℝ :=
  if s.active.Nonempty then
    ⨆ e : Fin m, ((engineDist v lam a ch s).toOuterMeasure {B | e ∈ B}).toReal
  else 0

/-- The expected process `γ̃^k_j` of Definition C.1 along a trajectory `ω` (indices from
`k = 1`): `γ̃^1_j = β^1_j`, `γ̃^{k+1}_j = (1 − p_{i_k})·γ̃^k_j`. -/
noncomputable def gammaTilde {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a : ℝ) (ch : AChoices n m) (j : Fin n)
    (ω : Traj n m) : ℕ → ℝ
  | 0 => (trajAt ω 0).beta v lam j
  | 1 => (trajAt ω 0).beta v lam j
  | k + 2 => (1 - pk v lam a ch (trajAt ω k)) * gammaTilde v lam a ch j ω (k + 1)

/-- `X_k = γ̃^k_j − β^k_j` (Theorem C.1), `β^k_j` the remaining value at the beginning of
iteration `k`. -/
noncomputable def alg3X {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a : ℝ) (ch : AChoices n m) (j : Fin n) (k : ℕ)
    (ω : Traj n m) : ℝ :=
  gammaTilde v lam a ch j ω k - (trajAt ω (k - 1)).beta v lam j

/-- `F_k` of Theorem C.1: the smallest σ-algebra making `X_1, …, X_k` measurable (a supremum of
σ-algebras, not of real numbers). -/
noncomputable def alg3Filtration {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a : ℝ) (ch : AChoices n m) (j : Fin n) (k : ℕ) :
    MeasurableSpace (Traj n m) :=
  ⨆ i ∈ Finset.Icc 1 k, MeasurableSpace.comap (alg3X v lam a ch j i) inferInstance

end MmsApsXos


