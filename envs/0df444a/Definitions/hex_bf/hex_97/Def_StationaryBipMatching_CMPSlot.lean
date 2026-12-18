-- Prove2me | Definitions.hex_bf.hex_97.Def_StationaryBipMatching_CMPSlot
-- name    : StationaryBipMatching_CMPSlot
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:05:41.196073+00:00
-- url     : https://prove2.me/theorems/bf9748c5-87c2-5cb5-9bd2-0018c5e477b5
-- title:
--   Binary-slot comparison chain and the limit bound $\Phi_j$
-- statement:
--   This file defines a discretised, binary-queue version of the comparison chain of Balanced Greedy, together with two explicit bounds on the probability that an online type finds no kept neighbour.
--
--   **Slot chain.** Fix rates $\lambda_i, \mu_i > 0$ for the offline types, rates $\gamma_k > 0$ for the online types, and a set $E$ of kept edges. Write $\Gamma_i = \sum_{k : (i,k) \in E} \gamma_k$ and $\nu_i = \mu_i + \Gamma_i$.
--
--   Each offline type $i$ is split into $L$ binary $\mathrm{TOP}$ slots and $L$ binary $\mathrm{BOT}$ slots. This mirrors the splitting into binary queues in Appendix D.3.1 of the source. In one step of length $h$, all slots move independently:
--   1. an empty slot of type $i$ fills with probability $h\lambda_i/(2L)$;
--   2. a full $\mathrm{TOP}$ slot of type $i$ empties with probability $h\nu_i$;
--   3. a full $\mathrm{BOT}$ slot of type $i$ empties with probability $h(\mu_i + D_i)$, where $D_i = \sum_{k : (i,k)\in E} \gamma_k \mathrm{TE}_k$ and $\mathrm{TE}_k = 1$ exactly when every $\mathrm{TOP}$ slot of every kept neighbour of $k$ is empty.
--
--   $\mathtt{slotStep}$ is the one-step transition operator acting on functions of a configuration. $\mathtt{topStep}$ is the same operator for the $\mathrm{TOP}$ slots alone; these evolve autonomously. $\mathtt{slotAvail}$ is the weighted availability $\sum_k w_k \mathbf 1[\text{some kept neighbour of } k \text{ has an occupied slot}]$.
--
--   **Discrete bound.** $\mathtt{slotDiscBound}\ L\ h\ N\ j$ is an explicit expression in the $\mathrm{TOP}$ one-time probabilities $T_N = \Pr[\mathrm{TE}_j(N)]$ and two-time probabilities $\Pr[\mathrm{TE}_k(n) \wedge \mathrm{TE}_j(N)]$. It bounds the probability that $j$ finds no kept neighbour after $N$ steps from the empty configuration.
--
--   **Limit bound.** Let $a_i = \lambda_i/(2\nu_i)$, $A_j = \sum_{i:(i,j)\in E} \lambda_i/\nu_i$, and $c(M) = (1-e^{-M})/M$. Define
--   $$q_{j,k}(v) = 1 - \exp\Big(-\sum_{l \in N_k \setminus N_j} a_l - \sum_{l \in N_k \cap N_j} a_l\big(1 - e^{-\nu_l v}\big)\Big),$$
--   $$Y_j = \sum_{i \in N_j} a_i \sum_{k \in N_i} \gamma_k \int_0^\infty e^{-\nu_i v}\, q_{j,k}(v)\, dv,$$
--   $$\Phi_j = e^{-A_j}\big(1 - c(A_j/2)\, Y_j\big).$$
--   Here $q_{j,k}(v)$ is the stationary probability that some $\mathrm{TOP}$ neighbour queue of $k$ is non-empty at time $-v$, given that all $\mathrm{TOP}$ neighbour queues of $j$ are empty at time $0$. $\Phi_j$ is the continuous-time limit of the discrete bound.
--
--   These objects split the proof of Lemma 3.11 into three parts: a probabilistic part (conditioning on the $\mathrm{TOP}$ path, as in Lemma 3.13), a limit part, and an analytic part (Claim 3.17 and the core set of Appendix D.7.1).
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching, arXiv:2411.08218v1, Section 3.3 (Definition 3.9, Lemmas 3.11, 3.13), Appendix D.3.1 (binary queues), D.5, D.7.1

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

/-!
# Binary-slot discretization of the comparison chain, and the limit bound `cmpPhi`

AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Section 3.3 (pp. 15-21) and
Appendix D.3.1 (binary queues), D.5 (Claim 3.17), D.7.1 (core set).

* The slot chain: each offline type `i` gets `L` binary `TOP` slots and `L` binary `BOT` slots
  (the paper's splitting into binary queues). In one step of length `h` every slot moves
  independently: an empty slot of type `i` fills with probability `h λ_i / (2L)`; a full `TOP`
  slot empties with probability `h (μ_i + Γ_i)`; a full `BOT` slot empties with probability
  `h (μ_i + D_i)`, where `D_i = Σ_{k ∈ N_i} γ_k TE_k` is read off the current `TOP` slots.
  `slotStep g` is the one-step transition operator applied to a function `g`; `topStep` is the
  same for the (autonomous) `TOP` part.
* `slotDiscBound`: an explicit upper bound on the probability that online type `j` finds no
  kept neighbour after `N` steps from the empty configuration, in terms of the `TOP` chain.
* `cmpPhi`: the continuous-time limit `e^{-A_j} (1 - c(A_j/2) Y_j)` of that bound, where
  `A_j = Σ_{i ∈ N_j} λ_i / (μ_i + Γ_i)`, `c(M) = (1 - e^{-M})/M`, and `Y_j` is the expected excess
  survival of the `BOT` nodes given that `j` sees its `TOP` neighbours empty.
-/

open MeasureTheory
open scoped Classical

namespace StationaryBipMatching

variable {m k : ℕ}

/-- Configurations of the slot chain: `L` binary `TOP` slots (first component) and `L` binary
`BOT` slots (second component) per offline type. -/
abbrev SlotCfg (m L : ℕ) := (Fin m → Fin L → Bool) × (Fin m → Fin L → Bool)

/-- Number of occupied slots of type `i`. -/
def slotCount {L : ℕ} (x : Fin m → Fin L → Bool) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun l => x i l = true).card

/-- The empty configuration. -/
def slotEmpty (m L : ℕ) : SlotCfg m L := (fun _ _ => false, fun _ _ => false)

/-- Transition probability of a two-state slot that fills with probability `p` and empties with
probability `q`. -/
def flipProb (p q : ℝ) : Bool → Bool → ℝ
  | false, false => 1 - p
  | false, true => p
  | true, false => q
  | true, true => 1 - q

/-- `ν_i = μ_i + Γ_i`, the per-node death rate of a `TOP` queue. -/
noncomputable def cmpNu (mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (i : Fin m) : ℝ :=
  mu i + cmpGamma gam E i

/-- One-step transition probability of the `TOP` slots. -/
noncomputable def topKernel (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (L : ℕ) (h : ℝ) (x x' : Fin m → Fin L → Bool) : ℝ :=
  ∏ i, ∏ l, flipProb (h * lam i / (2 * L)) (h * cmpNu mu gam E i) (x i l) (x' i l)

/-- One-step transition probability of the `BOT` slots, given the current `TOP` slots `x`. -/
noncomputable def botKernel (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (L : ℕ) (h : ℝ) (x z z' : Fin m → Fin L → Bool) : ℝ :=
  ∏ i, ∏ l, flipProb (h * lam i / (2 * L)) (h * (mu i + cmpDepl gam E (slotCount x) i))
    (z i l) (z' i l)

/-- The one-step transition operator of the slot chain. -/
noncomputable def slotStep (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (L : ℕ) (h : ℝ) (g : SlotCfg m L → ℝ) (σ : SlotCfg m L) : ℝ :=
  ∑ σ' : SlotCfg m L,
    topKernel lam mu gam E L h σ.1 σ'.1 * botKernel lam mu gam E L h σ.1 σ.2 σ'.2 * g σ'

/-- The one-step transition operator of the `TOP` slots alone. -/
noncomputable def topStep (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (L : ℕ) (h : ℝ) (g : (Fin m → Fin L → Bool) → ℝ) (x : Fin m → Fin L → Bool) : ℝ :=
  ∑ x', topKernel lam mu gam E L h x x' * g x'

/-- The weighted availability of a slot configuration (as a comparison-chain state with one
`BOT` sub-queue per type). -/
noncomputable def slotAvail (w : Fin k → ℝ) (E : Fin m → Fin k → Prop) {L : ℕ}
    (σ : SlotCfg m L) : ℝ :=
  cmpAvail w E ((slotCount σ.1, fun i _ => slotCount σ.2 i) : CmpState m 0)

/-- The chord slope `c(M) = (1 - e^{-M}) / M` of `e^{-y}` on `[0, M]`, with `c(0) = 1`. -/
noncomputable def expChord (M : ℝ) : ℝ :=
  if M = 0 then 1 else (1 - Real.exp (-M)) / M

/-- `A_j = Σ_{i ∈ N_j} λ_i / (μ_i + Γ_i)`. -/
noncomputable def cmpLoad (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (j : Fin k) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => E i j), lam i / cmpNu mu gam E i

/-- The explicit bound on the probability that `j` finds no kept neighbour after `N` steps of the
slot chain (step `h`, `L` slots) started empty. -/
noncomputable def slotDiscBound (lam mu : Fin m → ℝ) (gam : Fin k → ℝ)
    (E : Fin m → Fin k → Prop) (L : ℕ) (h : ℝ) (N : ℕ) (j : Fin k) : ℝ :=
  let x0 : Fin m → Fin L → Bool := fun _ _ => false
  let TE : Fin k → (Fin m → Fin L → Bool) → ℝ := fun j' x => cmpTE E (slotCount x) j'
  let TN : ℝ := ((topStep lam mu gam E L h)^[N] (TE j)) x0
  let T2 : ℕ → Fin k → ℝ := fun n kk =>
    ((topStep lam mu gam E L h)^[n]
      (fun x => TE kk x * ((topStep lam mu gam E L h)^[N - n] (TE j)) x)) x0
  let ρ : Fin m → ℝ := fun i => 1 - N * h * lam i / (2 * L)
  let θ : Fin m → ℝ := fun i => 1 - h * cmpNu mu gam E i
  Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => E i j),
      ρ i * (h * (lam i / 2) * ∑ u ∈ Finset.range N, θ i ^ u))) *
    (TN - expChord (cmpLoad lam mu gam E j / 2) *
      ∑ i ∈ Finset.univ.filter (fun i => E i j), ρ i * (h * (lam i / 2) *
        ∑ u ∈ Finset.range N, θ i ^ u * (h * ∑ n ∈ Finset.Ico (N - u) N,
          ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk * (TN - T2 n kk))))

/-- `a_i = λ_i / (2 (μ_i + Γ_i))`, the mean of the stationary `TOP` queue of type `i`. -/
noncomputable def cmpHalfLoad (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (i : Fin m) : ℝ :=
  lam i / (2 * cmpNu mu gam E i)

/-- `q_{j,k}(v)`: the stationary probability that some `TOP` neighbour queue of `k` is non-empty
at time `-v`, given that all `TOP` neighbour queues of `j` are empty at time `0`. -/
noncomputable def cmpQ (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (j kk : Fin k) (v : ℝ) : ℝ :=
  1 - Real.exp (-(∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ ¬ E l j),
      cmpHalfLoad lam mu gam E l +
    ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ E l j),
      cmpHalfLoad lam mu gam E l * (1 - Real.exp (-(cmpNu mu gam E l * v)))))

/-- `Y_j = Σ_{i ∈ N_j} a_i Σ_{k ∈ N_i} γ_k ∫_0^∞ e^{-ν_i v} q_{j,k}(v) dv`. -/
noncomputable def cmpGainY (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (j : Fin k) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => E i j), cmpHalfLoad lam mu gam E i *
    ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk *
      ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(cmpNu mu gam E i * v)) * cmpQ lam mu gam E j kk v

/-- `Φ_j = e^{-A_j} (1 - c(A_j/2) Y_j)`: the limit bound on the probability that `j` finds no
kept neighbour. -/
noncomputable def cmpPhi (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (j : Fin k) : ℝ :=
  Real.exp (-cmpLoad lam mu gam E j) *
    (1 - expChord (cmpLoad lam mu gam E j / 2) * cmpGainY lam mu gam E j)

end StationaryBipMatching


