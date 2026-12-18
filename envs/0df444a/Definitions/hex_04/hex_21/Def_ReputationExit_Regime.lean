-- Prove2me | Definitions.hex_04.hex_21.Def_ReputationExit_Regime
-- name    : ReputationExit_Regime
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:47.947031+00:00
-- url     : https://prove2.me/theorems/042135a0-4e05-5c80-a169-8bed78198868
-- title:
--   Repeated global game of regime change: information structure, dissidents' game, cutoff objects and c*(0)
-- statement:
--   The regime-change application of Section 5 from its primitives: the bound $\bar c>0$, the cost $\kappa$, the mean strength $\mu$, the density $p$ of $P_\theta$ and the density $q$ of $F_\varepsilon$; signals $x_i=\theta+\varsigma\varepsilon_i$. A unit continuum of dissidents is summarized by a measurable attack profile $\pi:\mathbb R\to[0,1]$ (the fraction attacking at each signal); aggregate attack $A(\theta)=\int\pi\,dF_{x\mid\theta}$; survival $f=P_\theta(A\le\theta)$; the long-run payoff $1-\kappa(c)$ on survival; first- and second-order beliefs $F_\theta(\cdot\mid x)$, $F_x(\cdot\mid x)$ computed from the densities; the interim gain $\mathbb E[(1+c)1\{\theta<A\}-c\mid x]$ from attacking; the dissidents' Nash correspondence; iterated deletion of strictly dominated strategies; cutoff strategies $1\{x<x^*\}$; the reputation environment with a given action set; $c^*(\varsigma)$ (lower Stackelberg actions on $C=[0,\bar c]$); $c^*(0)$, the set of subsequential limits of selections from $c^*(\varsigma)$ as $\varsigma\downarrow0$; $\operatorname{var}(\theta)$; the cost assumptions; and Assumption 3 at noise level $\varsigma$.
-- source:
--   arXiv:2404.18884v8, Section 5, Assumption 3, pp. 19-22

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

/-!
# The repeated global game of regime change (Section 5, pp. 19--22)

The regime chooses a punishment `c ∈ C` at cost `κ(c)`.  A unit continuum of dissidents observes
private signals `x_i = θ + ς ε_i` of the strength `θ ∼ P_θ` (density `p`, drawn i.i.d. each period),
with `ε_i ∼ F_ε` (density `q`), and attacks (`a_i = 1`) or not.  With aggregate attack `A`, the
regime survives iff `A ≤ θ`; then `f = P_θ(A ≤ θ)`, `v = 1 - κ(c)` on survival and `0` otherwise,
and a dissident's payoff is `a_i` if `θ < A` and `-a_i c` if `θ ≥ A` (p. 20).

The behaviour of the continuum is summarized by an *attack profile* `π : ℝ → [0,1]`, the fraction
of dissidents attacking at signal `x` (each dissident's payoff depends on the others only through
it).  An individual (possibly mixed) strategy is an attack profile as well.
-/

namespace ReputationExit

open Filter MeasureTheory Set Topology

noncomputable section

/-- Primitives of the regime-change game: the action bound `\bar c`, the cost `κ`, the mean
strength `μ`, the density `p` of `P_θ`, and the density `q` of `F_ε`. -/
structure RegimeGame where
  cmax : ℝ
  cmax_pos : 0 < cmax
  kappa : ℝ → ℝ
  mu : ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ

/-- Measurable attack profiles `π : ℝ → [0,1]`. -/
def AttackProfile : Type := {π : ℝ → ℝ // Measurable π ∧ ∀ x, π x ∈ Set.Icc (0 : ℝ) 1}

namespace RegimeGame

variable (G : RegimeGame)

/-- Aggregate attack at strength `θ`: `A(θ) = ∫ π dF_{x|θ} = ∫ π(θ + ς e) q(e) de`. -/
def attackMass (ς : ℝ) (π : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ e, π (θ + ς * e) * G.q e

/-- `f = P_θ(A ≤ θ)`: the regime survives the period. -/
def survivalProb (ς : ℝ) (π : ℝ → ℝ) : ℝ :=
  ∫ θ in {θ | G.attackMass ς π θ ≤ θ}, G.p θ

/-- Unnormalized posterior weight of `θ` given signal `x`. -/
def postWeight (ς x θ : ℝ) : ℝ := G.p θ * G.q ((x - θ) / ς)

/-- Density of the first-order belief `F_θ(·|x)`. -/
def postDensity (ς x θ : ℝ) : ℝ := G.postWeight ς x θ / ∫ t, G.postWeight ς x t

/-- `F_θ(θ|x)`. -/
def condCdfTheta (ς x θ : ℝ) : ℝ := ∫ t in Set.Iic θ, G.postDensity ς x t

/-- Density of the second-order belief `F_x(·|x)` about another dissident's signal. -/
def secondDensity (ς x x' : ℝ) : ℝ := ∫ θ, G.q ((x' - θ) / ς) / ς * G.postDensity ς x θ

/-- `F_x(x'|x)`. -/
def condCdfSignal (ς x x' : ℝ) : ℝ := ∫ t in Set.Iic x', G.secondDensity ς x t

/-- Marginal density of a signal. -/
def signalDensity (ς x : ℝ) : ℝ := ∫ θ, G.p θ * G.q ((x - θ) / ς) / ς

/-- The law of a dissident's signal. -/
def signalLaw (ς : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (G.signalDensity ς x))

/-- Interim gain from attacking rather than not at signal `x` when the cost of failure is `c` and
the others' attack profile is `π`: `E[(1+c) 1{θ < A(θ)} - c | x]`. -/
def gain (ς c : ℝ) (π : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ θ, ((1 + c) * ({θ' | θ' < G.attackMass ς π θ'}.indicator (fun _ => (1 : ℝ)) θ) - c) *
    G.postDensity ς x θ

/-- Interim gain against a mixed long-run action `γ` on `C`. -/
def gainMixed (ς : ℝ) {C : Set ℝ} (γ : PMF C) (π : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' c : C, (γ c).toReal * G.gain ς c π x

/-- Nash correspondence of the dissidents' game at `γ`: at every signal, attackers strictly gain
and non-attackers strictly lose nothing. -/
def nash (ς : ℝ) {C : Set ℝ} (γ : PMF C) : Set AttackProfile :=
  {π | ∀ x, (0 < G.gainMixed ς γ π.1 x → π.1 x = 1) ∧ (G.gainMixed ς γ π.1 x < 0 → π.1 x = 0)}

/-- Iterated deletion of strictly dominated strategies at cost `c`: round `k+1` keeps the profiles
that never take, at any signal, an action strictly dominated against all round-`k` profiles. -/
def undominated (ς c : ℝ) : ℕ → Set AttackProfile
  | 0 => Set.univ
  | k + 1 => {π ∈ undominated ς c k | ∀ x,
      ((∀ π' ∈ undominated ς c k, G.gain ς c π'.1 x < 0) → π.1 x = 0) ∧
      ((∀ π' ∈ undominated ς c k, 0 < G.gain ς c π'.1 x) → π.1 x = 1)}

/-- `π` survives iterated deletion of strictly dominated strategies. -/
def SurvivesIDSDS (ς c : ℝ) (π : AttackProfile) : Prop := ∀ k, π ∈ G.undominated ς c k

/-- The cutoff strategy `s(x) = 1{x < x*}`. -/
def cutoff (xs : ℝ) : AttackProfile :=
  ⟨(Set.Iio xs).indicator (fun _ => (1 : ℝ)),
    measurable_const.indicator measurableSet_Iio,
    fun x => by
      by_cases h : x ∈ Set.Iio xs <;> simp [Set.indicator, h]⟩

/-- The reputation environment of the regime game with noise `ς` and long-run action set `C`:
`N(γ)` is the dissidents' Nash correspondence, `f = P_θ(A ≤ θ)`, `f v = f (1-κ(c))`, trivial public
signal. -/
def toEnv (ς : ℝ) (C : Set ℝ) (h0 : (0 : ℝ) ∈ C) : Env AttackProfile Unit where
  C := C
  zero_mem := h0
  resp γ := G.nash ς γ
  surv π _ := G.survivalProb ς π.1
  pay π c := G.survivalProb ς π.1 * (1 - G.kappa c)
  sig _ _ _ := 1
  survSig π _ _ := G.survivalProb ς π.1

/-- The ς-game on the full action set `C = [0, \bar c]`. -/
def fullEnv (ς : ℝ) : Env AttackProfile Unit :=
  G.toEnv ς (Set.Icc 0 G.cmax) ⟨le_refl 0, G.cmax_pos.le⟩

/-- `c*(ς)`: lower Stackelberg actions of the ς-game. -/
def commitmentSet (ς : ℝ) : Set ℝ :=
  Subtype.val '' (G.fullEnv ς).stackelbergActions 1

/-- `c*(0) = limsup_{ς→0} c*(ς)`: the subsequential limits of selections (p. 21). -/
def cstarZero : Set ℝ :=
  {c | ∃ ςn cn : ℕ → ℝ, Tendsto ςn atTop (𝓝[>] 0) ∧
    (∀ k, cn k ∈ G.commitmentSet (ςn k)) ∧ Tendsto cn atTop (𝓝 c)}

/-- `var(θ) = ∫ (θ-μ)² p(θ) dθ`. -/
def variance : ℝ := ∫ θ, (θ - G.mu) ^ 2 * G.p θ

/-- Standing assumptions on the cost (p. 19): `κ` continuous, strictly increasing, `κ(0) = 0`,
`κ(\bar c) > 1`. -/
def CostStanding : Prop :=
  ContinuousOn G.kappa (Set.Icc 0 G.cmax) ∧ StrictMonoOn G.kappa (Set.Icc 0 G.cmax) ∧
  G.kappa 0 = 0 ∧ 1 < G.kappa G.cmax

/-- Assumption 3 (Informational Regularity) at noise level `ς`. -/
def Assumption3 (ς : ℝ) : Prop :=
  -- (1) strictly positive bounded continuous densities, symmetric, μ ∈ (0,1)
  Continuous G.q ∧ Continuous G.p ∧ (∀ x, 0 < G.q x) ∧ (∀ x, 0 < G.p x) ∧
  BddAbove (Set.range G.q) ∧ BddAbove (Set.range G.p) ∧
  Integrable G.q ∧ ∫ x, G.q x = 1 ∧ Integrable G.p ∧ ∫ x, G.p x = 1 ∧
  (∀ x, G.q (-x) = G.q x) ∧ (∀ x, G.p (G.mu + x) = G.p (G.mu - x)) ∧
  G.mu ∈ Set.Ioo (0 : ℝ) 1 ∧
  -- (2) first-order beliefs: positive differentiable density, decreasing in the signal
  (∀ x θ, 0 < G.postDensity ς x θ) ∧ (∀ x, Differentiable ℝ (G.postDensity ς x)) ∧
  (∀ θ, Antitone (fun x => G.condCdfTheta ς x θ)) ∧
  -- (3) second-order beliefs: positive differentiable density, decreasing in the signal
  (∀ x x', 0 < G.secondDensity ς x x') ∧ (∀ x, Differentiable ℝ (G.secondDensity ς x)) ∧
  (∀ x', Antitone (fun x => G.condCdfSignal ς x x'))

end RegimeGame

end

end ReputationExit


