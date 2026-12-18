-- Prove2me | Definitions.hex_d4.hex_c6.Def_PayPersuade_Loyalty
-- name    : PayPersuade_Loyalty
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:42.257273+00:00
-- url     : https://prove2.me/theorems/d4c63318-e84d-5523-82d6-4e867c351155
-- title:
--   Rideshare primitives, loyalty contracts (Definition 2), balanced incentives (Definition 3), and the two-ride objects
-- statement:
--   The rideshare game of §4.1. There are n rides with states and actions in {0,1}^n, u(a, θ) = Σ 1{a_i = θ_i} and v(a, θ) = Σ c_i a_i. The prior is a product of Bernoulli(μ₀^i) with μ₀^i ∈ (0, 1/2), states are i.i.d. over time, 0 < c_1 < ⋯ < c_n and c_i ≠ k. Defined here: the ride-i posterior μ^i and the ride-i experiment (the law of μ^i); ρ^∅_i, ρ^BP_i (posteriors 0 and 1/2) and ρ^FI_i; the excess demand N(λ); the marginal ride m (the first ride with N(c_m) ≤ δμ₀^m); λ* = min{c_m, k}; balanced incentives (Definition 3); and χ(λ). A loyalty contract (Definition 2) has stopping times T_1 ≤ ⋯ ≤ T_n of the history filtration, with ride i getting ρ^∅_i or ρ^BP_i before T_i and ρ^FI_i from T_i on. Conditions (E1)–(E4) of Lemma 4. For two rides: γ, χ, ρ^γ_2 and the first period in which ride 2 is accepted (p. 57).
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, §4.1 pp. 12–14, Appendix B pp. 36–37, Supplemental Appendix p. 57

import Definitions.hex_84.hex_81.Def_PayPersuade_Core
set_option linter.unusedSectionVars false

/-!
# The rideshare application: loyalty contracts (arXiv:2503.06007v6, §4.1 pp. 12–15,
Appendix B pp. 36–41, Supplemental Appendix pp. 54–60)

`n` rides, ride `i` good (`θᵢ = 1`) independently with probability `μ₀ⁱ ∈ (0, 1/2)`, independent
across rides and periods; accept (`aᵢ = 1`) or reject; `u(a, θ) = Σᵢ 1{aᵢ = θᵢ}`,
`v(a, θ) = Σᵢ cᵢ aᵢ` with `0 < c₁ < ⋯ < cₙ` and `cᵢ ≠ k`. Rides are indexed by `Fin n` (ride
`i + 1` of the paper is index `i`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PayPersuade

/-- States and actions of the rideshare game: a `0/1` value for each ride. -/
abbrev Rides (n : ℕ) := Fin n → Fin 2

/-- `u(a, θ) = Σᵢ 1{aᵢ = θᵢ}`. -/
def rideU (n : ℕ) (a θ : Rides n) : ℝ := ∑ i, if a i = θ i then (1 : ℝ) else 0

/-- `v(a, θ) = Σᵢ cᵢ aᵢ`. -/
def rideV {n : ℕ} (cost : Fin n → ℝ) (a _θ : Rides n) : ℝ := ∑ i, cost i * ((a i : ℕ) : ℝ)

/-- The Bernoulli law on `{0, 1}` with success probability `p`. -/
noncomputable def bernoulli01 (p : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

/-- The prior: rides independent, ride `i` good with probability `q i`. -/
noncomputable def ridePrior {n : ℕ} (q : Fin n → ℝ) : Measure (Rides n) :=
  Measure.pi fun i => bernoulli01 (q i)

/-- The rideshare environment (pp. 12–13) with ride values `cost` and prior probabilities `q`:
payoffs, i.i.d. states (no public signal), `0 < c₁ < ⋯ < cₙ`, `cᵢ ≠ k` and `μ₀ⁱ ∈ (0, 1/2)`. -/
def IsRideshare {n : ℕ} (E : Env (Rides n) (Rides n) Unit) (μ₀ : Belief (Rides n))
    (cost q : Fin n → ℝ) : Prop :=
  (∀ a θ, E.u a θ = rideU n a θ) ∧ (∀ a θ, E.v a θ = rideV cost a θ) ∧ E.IsIID μ₀ ∧
    (μ₀ : Measure (Rides n)) = ridePrior q ∧ StrictMono cost ∧ (∀ i, 0 < cost i) ∧
    (∀ i, cost i ≠ E.k) ∧ ∀ i, 0 < q i ∧ q i < 1 / 2

section Objects

variable {n : ℕ}

/-- `μⁱ`: the posterior probability that ride `i` is good. -/
noncomputable def ridePost (μ : Belief (Rides n)) (i : Fin n) : ℝ :=
  ((μ : Measure (Rides n)) {θ | θ i = 1}).toReal

/-- `aᵢ ∈ {0, 1}` as a real number. -/
def rideAct (a : Rides n) (i : Fin n) : ℝ := ((a i : ℕ) : ℝ)

/-- `ρᵢ`: the ride-`i` component of an experiment, i.e. the law of the posterior `μⁱ`. -/
noncomputable def rideMarginal (ρ : Measure (Belief (Rides n))) (i : Fin n) : Measure ℝ :=
  ρ.map fun μ => ridePost μ i

/-- `ρᵢ^∅`: no information about ride `i`. -/
noncomputable def expNone (q : Fin n → ℝ) (i : Fin n) : Measure ℝ := Measure.dirac (q i)

/-- `ρᵢ^BP`: posteriors `0` and `1/2`, Bayes-plausible at `μ₀ⁱ`. -/
noncomputable def expBP (q : Fin n → ℝ) (i : Fin n) : Measure ℝ :=
  ENNReal.ofReal (1 - 2 * q i) • Measure.dirac 0 + ENNReal.ofReal (2 * q i) • Measure.dirac (1 / 2)

/-- `ρᵢ^FI`: reveals ride `i` (posteriors `0` and `1`). -/
noncomputable def expFI (q : Fin n → ℝ) (i : Fin n) : Measure ℝ :=
  ENNReal.ofReal (1 - q i) • Measure.dirac 0 + ENNReal.ofReal (q i) • Measure.dirac 1

/-- The excess demand `N(λ) = Σ_{cᵢ > λ} (1 - 2μ₀ⁱ) - δ Σ_{cᵢ < λ} μ₀ⁱ` (p. 13). -/
noncomputable def excessDemand (cost q : Fin n → ℝ) (δ lam : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => lam < cost i), (1 - 2 * q i) -
    δ * ∑ i ∈ Finset.univ.filter (fun i => cost i < lam), q i

/-- `m` is the first ride whose information covers its own excess demand: `N(c_m) ≤ δ μ₀ᵐ`
and `N(c_j) > δ μ₀ʲ` for every earlier ride `j` (p. 13). -/
def IsMarginalRide (cost q : Fin n → ℝ) (δ : ℝ) (m : Fin n) : Prop :=
  excessDemand cost q δ (cost m) ≤ δ * q m ∧
    ∀ j < m, δ * q j < excessDemand cost q δ (cost j)

/-- `λ* = min {c_m, k}`. -/
noncomputable def clearingPrice (cost : Fin n → ℝ) (k : ℝ) (m : Fin n) : ℝ := min (cost m) k

/-- Definition 3: incentives are balanced if `N(λ*) ≥ 0` or
`(1 - δ)(1 - 2μ₀ᵐ) + N(λ*) ≤ δ μ₀ᵐ`. -/
def Balanced (cost q : Fin n → ℝ) (δ k : ℝ) (m : Fin n) : Prop :=
  0 ≤ excessDemand cost q δ (clearingPrice cost k m) ∨
    (1 - δ) * (1 - 2 * q m) + excessDemand cost q δ (clearingPrice cost k m) ≤ δ * q m

/-- `χ(λ) = Σᵢ max{cᵢ - λ, 0}(1 - 2μ₀ⁱ) + δ Σᵢ max{λ - cᵢ, 0} μ₀ⁱ` (p. 37). -/
noncomputable def tradeGains (cost q : Fin n → ℝ) (δ lam : ℝ) : ℝ :=
  ∑ i, max (cost i - lam) 0 * (1 - 2 * q i) + δ * ∑ i, max (lam - cost i) 0 * q i

/-- The history filtration on trajectories: `F_τ` is generated by the period-`τ` history. -/
noncomputable abbrev historyFiltration (Θ A S : Type*) [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace S] :=
  MeasureTheory.Filtration.piLE (X := fun _ : ℕ => Rec Θ A S)

end Objects

section Play

variable {n : ℕ} {E : Env (Rides n) (Rides n) Unit} {μ₀ : Belief (Rides n)}

/-- The ride-`i` experiment in period `τ` along a trajectory. -/
noncomputable def rideExpAt (σ : Contract E μ₀) (x : Path (Rides n) (Rides n) Unit) (τ : ℕ)
    (i : Fin n) : Measure ℝ :=
  rideMarginal (σ.experiment τ (x.hist τ)) i

/-- Definition 2: `σ` is a loyalty contract with promotion dates `T₁ ≤ ⋯ ≤ Tₙ` (stopping times
for the history filtration, possibly infinite): for almost every `h_τ`, ride `i` gets `ρᵢ^∅` or
`ρᵢ^BP` before `Tᵢ` and `ρᵢ^FI` from `Tᵢ` on. -/
def IsLoyaltyContract (q : Fin n → ℝ) (σ : Contract E μ₀)
    (T : Fin n → Path (Rides n) (Rides n) Unit → WithTop ℕ) : Prop :=
  (∀ i, IsStoppingTime (historyFiltration (Rides n) (Rides n) Unit) (T i)) ∧
  (∀ x, Monotone fun i => T i x) ∧
  ∀ τ : ℕ, ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, ∀ i,
    ((τ : WithTop ℕ) < T i x → rideExpAt σ x τ i = expNone q i ∨ rideExpAt σ x τ i = expBP q i) ∧
    (T i x ≤ τ → rideExpAt σ x τ i = expFI q i)

/-- (E1): in period 0, `2μⁱ ≤ aᵢ`, with equality if `cᵢ < λ`, and `aᵢ = 1` if `cᵢ > λ`. -/
def CondE1 (cost : Fin n → ℝ) (lam : ℝ) (σ : Contract E μ₀) : Prop :=
  ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, ∀ i,
    2 * ridePost (x.rec 0).post i ≤ rideAct (x.rec 0).recAct i ∧
    (cost i < lam → 2 * ridePost (x.rec 0).post i = rideAct (x.rec 0).recAct i) ∧
    (lam < cost i → rideAct (x.rec 0).recAct i = 1)

/-- (E2): in every period `τ ≥ 1`, almost surely `θᵢ ≤ aᵢ`, with equality if `cᵢ < λ`, and
`aᵢ = 1` if `cᵢ > λ` (stated on the joint law `Q_τ` of state and action). -/
def CondE2 (cost : Fin n → ℝ) (lam : ℝ) (σ : Contract E μ₀) : Prop :=
  ∀ τ, 1 ≤ τ → ∀ i, outcomeLaw σ (E.noInfoPenal μ₀) τ
    {p | ¬ (rideAct p.1 i ≤ rideAct p.2 i ∧ (cost i < lam → rideAct p.1 i = rideAct p.2 i) ∧
      (lam < cost i → rideAct p.2 i = 1))} = 0

/-- (E3): Receiver's obedience constraint binds in period 0. -/
def CondE3 (σ : Contract E μ₀) : Prop :=
  ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey,
    obeyValue σ (E.noInfoPenal μ₀) 0 (x.hist 0) (x.rec 0).post (x.rec 0).recAct =
      deviationValue E (x.rec 0).post

/-- (E4): if `λ < k`, then `T(σ) = 0`. -/
def CondE4 (lam : ℝ) (σ : Contract E μ₀) : Prop :=
  lam < E.k → transferValue σ (E.noInfoPenal μ₀) = 0

/-! ### Two rides (Supplemental Appendix, p. 57) -/

/-- `γ = δ/(1-δ) (μ₀¹ + μ₀²)`. -/
noncomputable def twoRideGamma (q : Fin 2 → ℝ) (δ : ℝ) : ℝ := δ / (1 - δ) * (q 0 + q 1)

/-- `χ = 2μ₀² / (1 - γ)`. -/
noncomputable def twoRideChi (q : Fin 2 → ℝ) (δ : ℝ) : ℝ := 2 * q 1 / (1 - twoRideGamma q δ)

/-- `ρ₂^γ`: posteriors `0` and `(1-γ)/2` on ride 2, the latter with probability `χ`. -/
noncomputable def expGamma (q : Fin 2 → ℝ) (δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - twoRideChi q δ) • Measure.dirac 0 +
    ENNReal.ofReal (twoRideChi q δ) • Measure.dirac ((1 - twoRideGamma q δ) / 2)

/-- The first period in which ride 2 is accepted (`⊤` if never). -/
noncomputable def firstAcceptRide2 (x : Path (Rides 2) (Rides 2) Unit) : WithTop ℕ :=
  sInf ((fun τ : ℕ => (τ : WithTop ℕ)) '' {τ | rideAct (x.rec τ).act 1 = 1})

end Play

end PayPersuade


