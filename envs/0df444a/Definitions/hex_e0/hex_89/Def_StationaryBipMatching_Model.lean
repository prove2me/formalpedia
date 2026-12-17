-- Prove2me | Definitions.hex_e0.hex_89.Def_StationaryBipMatching_Model
-- name    : StationaryBipMatching_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:53.386246+00:00
-- url     : https://prove2.me/theorems/e0897707-2a75-5318-96e3-e4427c07153a
-- title:
--   Online stationary bipartite matching: instances, gain, OPT_on and OPT_off
-- statement:
--   An instance has offline types $I=\{0,\dots,m-1\}$ and online types $J=\{0,\dots,k-1\}$. Offline nodes of type $i$ arrive as a Poisson process of rate $\lambda_i>0$ and each leaves after an independent $\mathrm{Exp}(\mu_i)$ time, $\mu_i>0$; online nodes of type $j$ arrive at rate $\gamma_j>0$ and must be matched on arrival, to a present and unmatched offline node, or never. Matching types $i$ and $j$ earns $r_{i,j}\ge 0$.
--
--   The instance is embedded in the published stationary matching model `DynStochMatching.Reward.Instance (m+k)` (offline types first, offline lifetimes exponential, online lifetimes immediate, reward $r_{i,j}$ between the sides and $0$ within a side). Policies, admissibility (non-anticipation with respect to the observed history and private coins), and the expected average reward $\mathrm{Gain}(\pi)=\liminf_{t\to\infty} t^{-1}\,\mathbb E[\text{reward of }\pi\text{ on }[0,t]]$ are the published ones; $\mathrm{OPT}_{\rm on}$ is the supremum of $\mathrm{Gain}$ over admissible policies.
--
--   $\mathrm{OPT}_{\rm off}$ is the long-run average of the clairvoyant optimum: for each sample path, the largest reward on $[0,t]$ of a matching feasible on that path (every match made at a time when both nodes are present, so an online node only at its own arrival; no node matched twice), averaged as $\liminf_{t\to\infty} t^{-1}\,\mathbb E[\cdot]$.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Section 1, pp. 2–3 (Problem formulation); positive rates p. 6

import Definitions.hex_c7.hex_28.Def_DynStochMatching_Reward_Policies

/-!
# Online stationary bipartite matching: instances, gain, `OPT_on`, `OPT_off`

AmaniHamedani, Aouad, Pollner and Saberi, *Improved Approximations for Stationary Bipartite
Matching: Beyond Probabilistic Independence*, arXiv:2411.08218v1, Section 1, pp. 2–3
("Problem formulation") and p. 6 (positive rates).

The paper's model is the bipartite-asymmetric case of the published stationary matching model
`DynStochMatching.Reward` (Aouad–Saritaç): offline types have exponential patience, online types
depart immediately. A `Market m k` carries the paper's data for offline types `I = Fin m` and
online types `J = Fin k`; `Market.toInstance` embeds it in the published `Instance (m + k)`,
offline types first. Policies, admissibility (non-anticipation), the expected average reward
`averageReward` (`liminf_t t⁻¹ E[reward on [0,t]]`) and its supremum `optimalReward` over
admissible policies are the published definitions, unchanged.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- An instance of online stationary bipartite matching (arXiv:2411.08218v1, pp. 2–3):
offline types `Fin m` arrive at Poisson rates `λ_i > 0` and leave after `Exp(μ_i)` times,
`μ_i > 0`; online types `Fin k` arrive at Poisson rates `γ_j > 0`; matching an online node of
type `j` to an offline node of type `i` earns `r_{i,j} ≥ 0`. -/
structure Market (m k : ℕ) where
  /-- `λ_i`, the arrival rate of offline type `i`. -/
  offRate : Fin m → ℝ
  /-- `μ_i`, the rate of the exponential patience of offline type `i`. -/
  patience : Fin m → ℝ
  /-- `γ_j`, the arrival rate of online type `j`. -/
  onRate : Fin k → ℝ
  /-- `r_{i,j}`. -/
  reward : Fin m → Fin k → ℝ
  offRate_pos : ∀ i, 0 < offRate i
  patience_pos : ∀ i, 0 < patience i
  onRate_pos : ∀ j, 0 < onRate j
  reward_nonneg : ∀ i j, 0 ≤ reward i j

namespace Market

variable {m k : ℕ}

/-- The arrival rates of all `m + k` types, offline types first. -/
noncomputable def allRates (M : Market m k) : Fin (m + k) → ℝ :=
  Fin.append M.offRate M.onRate

theorem allRates_pos (M : Market m k) (a : Fin (m + k)) : 0 < M.allRates a := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp [allRates, M.offRate_pos i]
  · simp [allRates, M.onRate_pos j]

/-- Offline types (the first `m`) have exponential lifetimes `Exp(μ_i)`; online types depart
immediately (they must be matched on arrival or never). -/
noncomputable def lifetimes (M : Market m k) : Fin (m + k) → Lifetime :=
  Fin.addCases (fun i => Lifetime.exponential (M.patience i) (M.patience_pos i))
    (fun _ => Lifetime.immediate)

/-- The symmetric reward on `Fin (m + k)`: `r_{i,j}` between offline `i` and online `j`, zero
between two nodes of the same side. -/
noncomputable def pairRewardFn (M : Market m k) (a b : Fin (m + k)) : ℝ :=
  Fin.addCases (motive := fun _ => ℝ)
    (fun i => Fin.addCases (motive := fun _ => ℝ) (fun _ => 0) (fun j => M.reward i j) b)
    (fun j => Fin.addCases (motive := fun _ => ℝ) (fun i => M.reward i j) (fun _ => 0) b) a

theorem pairRewardFn_symm (M : Market m k) (a b : Fin (m + k)) :
    M.pairRewardFn a b = M.pairRewardFn b a := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a <;>
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b <;> simp [pairRewardFn]

/-- The market as an instance of the published stationary matching model. -/
noncomputable def toInstance (M : Market m k) : Instance (m + k) where
  arrivalRate := M.allRates
  positive := M.allRates_pos
  lifetime := M.lifetimes
  reward := M.pairRewardFn
  symmetric := M.pairRewardFn_symm

/-- The side map: `true` on offline types, `false` on online types. -/
def side : Fin (m + k) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false)

/-- `Gain(ALG) = liminf_{t→∞} E[ALG[0,t]]/t` (p. 3): the published expected average reward of
a matching policy on this market. -/
noncomputable def gain (M : Market m k) (π : MatchingPolicy) : EReal :=
  averageReward M.toInstance π

/-- `OPT_on` (p. 3): the supremum of the gain over all admissible (non-anticipating) policies. -/
noncomputable def optOn (M : Market m k) : EReal :=
  optimalReward M.toInstance

/-- The clairvoyant reward on `[0,t]` along one sample path: the largest reward on `[0,t]` of a
matching that is feasible on that path (every match is made at a time when both nodes are
present, so an online node can only be matched at its own arrival time; no node is matched
twice). The matching may use the whole path, including all future arrivals and departures. -/
noncomputable def offlineReward (M : Market m k) (t : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ⨆ (π : MatchingPolicy) (_ : feasiblePath M.toInstance π ω),
    accumulatedRewardPart M.toInstance π true t ω

/-- `OPT_off` (p. 3): the long-run average expected reward of the optimal offline algorithm,
which knows all arrival and departure times a priori; averaged as `Gain` is, by
`liminf_{t→∞} t⁻¹ E[max reward on [0,t]]`. -/
noncomputable def optOff (M : Market m k) : EReal :=
  Filter.liminf (fun t : ℝ => (t⁻¹ : ℝ) * (∫⁻ ω, M.offlineReward t ω ∂seedLaw).toEReal)
    Filter.atTop

end Market

end StationaryBipMatching


