-- Prove2me | Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
-- name    : AuctionsExperiments_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:59.667542+00:00
-- url     : https://prove2.me/theorems/17706bd4-cf11-510a-82c1-2e93347e0623
-- title:
--   Section 2 and Appendix A.1-A.2, pp. 8-10, 28 — baseline model: standard auctions, symmetric monotone equilibria, bid distributions, Lehmann's accuracy order, MLRP, rank probabilities
-- statement:
--   The baseline model of Section 2. A **value family** consists of a measurable state space $\Theta\subseteq\mathbb R$ and, for each $\theta\in\Theta$, a value distribution $F_\theta$ supported on a bounded interval $I_\theta=[\underline v_\theta,\overline v_\theta)\subseteq\mathbb R_+$ with a density $f_\theta$ that is continuous and strictly positive on $(\underline v_\theta,\overline v_\theta)$ (the version of the density is fixed to vanish off this open interval) and integrates to $1$. The family satisfies the **MLRP** if $f_\theta(v')f_{\theta'}(v)\le f_\theta(v)f_{\theta'}(v')$ for all $v>v'$ and $\theta>\theta'$.
--
--   A **standard auction** with $n$ bidders is a profile of payment functions $\psi_\ell:\mathbb R^n_+\to\mathbb R_+$, one per rank $\ell$, each measurable, increasing, symmetric under permutations of the bidders, and equal to $0$ whenever the $\ell$-th highest bid $b_{(\ell)}$ is $0$; the highest-ranked bidder receives the good, and ties are broken by a deterministic rule ranking the bidders consistently with their bids. Examples: the $k$-th-price auction ($\psi_1=b_{(k)}$, $\psi_\ell=0$ otherwise), the all-pay auction ($\psi_\ell=b_{(\ell)}$), the own-pay auction with weights $\alpha\in\mathbb R^n_+$ ($\psi_\ell=\alpha_\ell b_{(\ell)}$) and the war of attrition ($\psi_1=b_{(2)}$, $\psi_\ell=b_{(\ell)}$ for $\ell\ge2$). Ranks are counted from $0$ in Lean.
--
--   A **symmetric monotone equilibrium** of $\psi$ is a family of bidding functions $b_\theta$, each continuous, strictly increasing and nonnegative on $I_\theta$, such that at every state $\theta$, for every bidder and every type $v\in I_\theta$, bidding $b_\theta(v)$ maximises $v\cdot P(\text{win})-E[\text{payment}]$ over all bids in $\mathbb R_+$ when the other bidders' values are i.i.d. $F_\theta$ and they bid according to $b_\theta$. The **bid distribution** $G_\theta$ is the law of $b_\theta(v)$, $v\sim F_\theta$. The **left inverse** is $b_\theta^{-1}(x)=\inf\{v\in I_\theta: b_\theta(v)\ge x\}$ ($\inf\emptyset=\overline v_\theta$); $b_\theta(\overline v_\theta)$ denotes $\lim_{v\to\overline v_\theta}b_\theta(v)\in(-\infty,+\infty]$. The **right inverse** of a cdf is $G^{-1}(x)=\sup\{b\in\operatorname{supp}G: G(b)\le x\}$ ($\sup\emptyset=0$, possibly $+\infty$). $G$ is **more accurate** than $\hat G$ if $G_\theta^{-1}(\hat G_\theta(b))\ge G_{\theta'}^{-1}(\hat G_{\theta'}(b))$ for all $\theta>\theta'$ in $\Theta$ and $b\in\mathbb R_+$. A family of laws $(G_\theta)$ satisfies the **MLRP** if $G_{\theta'}\le_{lr}G_\theta$ for $\theta>\theta'$: both have densities $g,h$ with respect to a common measure with $g(y)h(x)\le g(x)h(y)$ for $x\le y$. Finally $\phi_i(x)=\frac{n!}{(n-i)!(i-1)!}x^{n-i}(1-x)^{i-1}$, $p_i(x)=\phi_i(x)/\sum_j\phi_j(x)$, and the conditional expected payment of the rank-$i$ bidder of type $v$ is computed by the Markov property of order statistics (higher values i.i.d. $F_\theta$ conditioned on $[v,\infty)$, lower ones conditioned on $(-\infty,v]$).
-- source:
--   arXiv:2609.21168v1, Section 2, pp. 8-10; footnotes 7, 9; Appendix A.2, p. 28

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

noncomputable section

namespace AuctionsExperiments

/-! The baseline model of Frick, Iijima, Ishii and Wu, *Auctions as Experiments*
(arXiv:2609.21168v1, Section 2, pp. 8-10, and Appendix A.1-A.3, pp. 28-30).

Conventions.
* Bidders are `Fin n`. Ranks are also `Fin n`, counted from `0`: the paper's rank `ℓ ∈ {1,…,n}`
  (the `ℓ`-th highest bidder) is the Lean rank `ℓ - 1`. Payment functions are indexed by these
  ranks: `ψ ℓ` is the paper's `ψ_{ℓ+1}`.
* `orderStat b k` is the paper's `b_(k)`, the `k`-th highest entry of `b`, for `1 ≤ k ≤ n`
  (1-based, as in the paper).
* A state `θ` is a real number; the value distribution `F_θ` has the density `f θ`, chosen to be
  `0` outside the open interval `(v_low θ, v_high θ)`.
* Expected payoffs are computed in `ℝ≥0∞` (`lintegral`), since values and payments are
  nonnegative; a bidder's interim payoff `v · P(win) − E[payment]` is compared through the
  equivalent inequality with both payments moved to the other side. -/

/-- The `k`-th highest entry `b_(k)` of a bid (or value) profile, `1 ≤ k ≤ n` (1-based, as in the
paper, p. 8); `0` for `k` outside `1, …, n` (never used there). `Tuple.sort b` sorts `b` in
increasing order, so the `k`-th highest entry sits at sorted position `n - k`. -/
def orderStat {n : ℕ} (b : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then b (Tuple.sort b ⟨n - k, by omega⟩) else 0

/-- A deterministic tie-breaking rule (p. 8): it ranks the bidders strictly at every bid profile,
consistently with the bids. `rank b i = 0` means that bidder `i` is the highest-ranked bidder. -/
structure TieBreak (n : ℕ) where
  /-- the rank of each bidder at the bid profile `b` (`0` = highest) -/
  rank : (Fin n → ℝ) → Fin n ≃ Fin n
  /-- a strictly higher bid gets a strictly better (smaller) rank -/
  consistent : ∀ (b : Fin n → ℝ) (i j : Fin n), b j < b i → rank b i < rank b j

/-- A standard auction (pp. 8-9) is given by its payment functions `ψ ℓ : ℝ^n_+ → ℝ_+`, one per
rank `ℓ` (Lean rank `ℓ` = paper rank `ℓ + 1`): each is increasing, symmetric under permutations
of the bidders (hence a function of the order statistics), and `ψ ℓ b = 0` whenever the
`(ℓ+1)`-th highest bid `b_(ℓ+1)` is `0`. Measurability of each `ψ ℓ` makes the expected payments
defined. The highest-ranked bidder receives the good. -/
def IsStandardAuction {n : ℕ} (ψ : Fin n → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ ℓ, Measurable (ψ ℓ)) ∧
  (∀ ℓ (b : Fin n → ℝ), (∀ i, 0 ≤ b i) → 0 ≤ ψ ℓ b) ∧
  (∀ ℓ (b b' : Fin n → ℝ), (∀ i, 0 ≤ b i) → b ≤ b' → ψ ℓ b ≤ ψ ℓ b') ∧
  (∀ ℓ (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), ψ ℓ (b ∘ σ) = ψ ℓ b) ∧
  (∀ ℓ (b : Fin n → ℝ), (∀ i, 0 ≤ b i) → orderStat b (ℓ.val + 1) = 0 → ψ ℓ b = 0)

/-- The `k`-th-price auction (p. 9), `k` 1-based: the winner pays the `k`-th highest bid `b_(k)`,
all other bidders pay nothing. `k = 1`: first-price; `k = 2`: second-price. -/
def kthPrice (n k : ℕ) : Fin n → (Fin n → ℝ) → ℝ :=
  fun ℓ b => if ℓ.val = 0 then orderStat b k else 0

/-- The all-pay auction (p. 9): every bidder pays her own bid, `ψ_ℓ = b_(ℓ)`. -/
def allPay (n : ℕ) : Fin n → (Fin n → ℝ) → ℝ :=
  fun ℓ b => orderStat b (ℓ.val + 1)

/-- The own-pay auction with weight vector `α ∈ ℝ^n_+` (p. 19): `ψ_ℓ = α_ℓ b_(ℓ)`
(`α ℓ` is the weight of the Lean rank `ℓ`, i.e. of the paper's rank `ℓ + 1`). -/
def ownPay (n : ℕ) (α : Fin n → ℝ) : Fin n → (Fin n → ℝ) → ℝ :=
  fun ℓ b => α ℓ * orderStat b (ℓ.val + 1)

/-- The war-of-attrition auction (Remark 5, p. 19): `ψ_1 = b_(2)` and `ψ_ℓ = b_(ℓ)` for `ℓ ≥ 2`. -/
def warOfAttrition (n : ℕ) : Fin n → (Fin n → ℝ) → ℝ :=
  fun ℓ b => if ℓ.val = 0 then orderStat b 2 else orderStat b (ℓ.val + 1)

/-- A family of value distributions `(F_θ)_{θ ∈ Θ}` satisfying the support and density
assumptions of Section 2 (p. 8), without the MLRP (see `ValueFamily.MLRP`): `Θ ⊆ ℝ` is measurable;
`F_θ` is supported on the bounded interval `I_θ = [v_low θ, v_high θ) ⊆ ℝ_+` and has the density
`f θ`, continuous and strictly positive on `(v_low θ, v_high θ)`; the version of the density is
fixed to be `0` off that open interval. -/
structure ValueFamily where
  /-- the state space `Θ` -/
  Θ : Set ℝ
  /-- `f θ v`, the density of `F_θ` at `v` -/
  f : ℝ → ℝ → ℝ
  /-- the lower endpoint of the support `I_θ` -/
  vlo : ℝ → ℝ
  /-- the upper endpoint of the support `I_θ` -/
  vhi : ℝ → ℝ
  measurableSet_Θ : MeasurableSet Θ
  vlo_nonneg : ∀ θ ∈ Θ, 0 ≤ vlo θ
  vlo_lt_vhi : ∀ θ ∈ Θ, vlo θ < vhi θ
  f_continuousOn : ∀ θ ∈ Θ, ContinuousOn (f θ) (Ioo (vlo θ) (vhi θ))
  f_pos : ∀ θ ∈ Θ, ∀ v ∈ Ioo (vlo θ) (vhi θ), 0 < f θ v
  f_zero : ∀ θ ∈ Θ, ∀ v ∉ Ioo (vlo θ) (vhi θ), f θ v = 0
  f_total : ∀ θ ∈ Θ, ∫⁻ v, ENNReal.ofReal (f θ v) = 1

namespace ValueFamily

variable (E : ValueFamily)

/-- The MLRP of `(F_θ)` (p. 8): `f_θ(v') f_θ'(v) ≤ f_θ(v) f_θ'(v')` for all `v > v'`, `θ > θ'`. -/
def MLRP : Prop :=
  ∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, θ' < θ → ∀ v v' : ℝ, v' < v →
    E.f θ v' * E.f θ' v ≤ E.f θ v * E.f θ' v'

/-- The support interval `I_θ = [v_low θ, v_high θ)` (p. 8). -/
def I (θ : ℝ) : Set ℝ := Ico (E.vlo θ) (E.vhi θ)

/-- The value distribution `F_θ` as a measure on `ℝ`. -/
def valueLaw (θ : ℝ) : Measure ℝ := volume.withDensity (fun v => ENNReal.ofReal (E.f θ v))

/-- The cdf `F_θ(v)`. -/
def cdf (θ v : ℝ) : ℝ := (E.valueLaw θ (Iic v)).toReal

/-- The quantile function `F_θ^{-1}` on `[0, 1]`: the least `v ∈ [v_low θ, v_high θ]` with
`x ≤ F_θ(v)` (so `F_θ^{-1}(0) = v_low θ`). -/
def quantile (θ x : ℝ) : ℝ := sInf {v | v ∈ Icc (E.vlo θ) (E.vhi θ) ∧ x ≤ E.cdf θ v}

end ValueFamily

/-- The law of a value profile `w ∈ ℝ^n` given that bidder `i`'s value is `v`, when the values
are i.i.d. with law `F` (independent private values): coordinate `i` is `v`, all other
coordinates are independent draws from `F`. -/
def iidGiven {n : ℕ} (F : Measure ℝ) (i : Fin n) (v : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (Function.update (fun _ : Fin n => F) i (Measure.dirac v))

/-- An auction mechanism on bid profiles: whether bidder `i` receives a unit at the bid profile
`b`, and what she pays. -/
structure Mechanism (n : ℕ) where
  /-- bidder `i` receives a unit at the bid profile `b` -/
  wins : (Fin n → ℝ) → Fin n → Prop
  /-- the payment of bidder `i` at the bid profile `b` -/
  pay : (Fin n → ℝ) → Fin n → ℝ

/-- The mechanism of the standard auction `ψ` with tie-breaking rule `tb` and `m` units
(`m = 1` in Sections 2-5.2; Section 5.3's multi-unit auctions have `m > 1`): the `m`
highest-ranked bidders receive a unit, and the bidder of (Lean) rank `ℓ` pays `ψ ℓ b`. -/
def standardMech {n : ℕ} (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n) (m : ℕ) :
    Mechanism n where
  wins b i := (tb.rank b i).val < m
  pay b i := ψ (tb.rank b i) b

/-- The bid profile when every bidder `j ≠ i` bids `β (w j)` and bidder `i` bids `x`. -/
def bidProfile {n : ℕ} (β : ℝ → ℝ) (w : Fin n → ℝ) (i : Fin n) (x : ℝ) : Fin n → ℝ :=
  Function.update (fun j => β (w j)) i x

/-- Bidder `i`'s expected gross gain `E[val_i(w) · 1{i wins}]` from bidding `x` while the others
bid according to `β`, the value profile `w` having law `μ`. -/
def gain {n : ℕ} (M : Mechanism n) (val : Fin n → (Fin n → ℝ) → ℝ) (μ : Measure (Fin n → ℝ))
    (β : ℝ → ℝ) (i : Fin n) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, {w | M.wins (bidProfile β w i x) i}.indicator (fun w => ENNReal.ofReal (val i w)) w ∂μ

/-- Bidder `i`'s expected payment from bidding `x` while the others bid according to `β`. -/
def cost {n : ℕ} (M : Mechanism n) (μ : Measure (Fin n → ℝ)) (β : ℝ → ℝ) (i : Fin n) (x : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (M.pay (bidProfile β w i x) i) ∂μ

/-- The action `a` is a best response of bidder `i` among the actions in `D`: for every
`x ∈ D`, `gain(x) − cost(x) ≤ gain(a) − cost(a)`, written without subtraction. -/
def IsBestResponse {n : ℕ} (M : Mechanism n) (val : Fin n → (Fin n → ℝ) → ℝ)
    (μ : Measure (Fin n → ℝ)) (β : ℝ → ℝ) (i : Fin n) (a : ℝ) (D : Set ℝ) : Prop :=
  ∀ x ∈ D, gain M val μ β i x + cost M μ β i a ≤ gain M val μ β i a + cost M μ β i x

/-- Private values: bidder `i`'s value is her own coordinate `w i`. -/
def privateVal {n : ℕ} : Fin n → (Fin n → ℝ) → ℝ := fun i w => w i

/-- A symmetric monotone equilibrium at one state (p. 9): all bidders use the bidding function
`β`, continuous, strictly increasing and nonnegative on the type interval `I`, and for every
bidder `i` and type `v ∈ I`, bidding `β v` is a best response among all bids `x ∈ ℝ_+`, the value
profile given `v_i = v` having law `μ i v`. -/
def IsSymMonoEqAt {n : ℕ} (M : Mechanism n) (val : Fin n → (Fin n → ℝ) → ℝ)
    (μ : Fin n → ℝ → Measure (Fin n → ℝ)) (I : Set ℝ) (β : ℝ → ℝ) : Prop :=
  ContinuousOn β I ∧ StrictMonoOn β I ∧ (∀ v ∈ I, 0 ≤ β v) ∧
    ∀ i : Fin n, ∀ v ∈ I, IsBestResponse M val (μ i v) β i (β v) (Ici 0)

/-- A symmetric monotone equilibrium `(β θ)_{θ ∈ Θ}` of the standard auction `ψ` (tie-breaking
rule `tb`) in the baseline model with `n` buyers (p. 9): at every state `θ ∈ Θ`, buyers know `θ`,
values are i.i.d. `F_θ` and `β θ` is a symmetric monotone equilibrium of the resulting independent
private value auction. -/
def IsSymMonoEq (E : ValueFamily) (n : ℕ) (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n)
    (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ∈ E.Θ, IsSymMonoEqAt (standardMech ψ tb 1) privateVal
    (fun i v => iidGiven (E.valueLaw θ) i v) (E.I θ) (β θ)

/-- The bid distribution `G_θ` (p. 9): the law of `β θ (v)` for `v ∼ F_θ`. -/
def bidLaw (E : ValueFamily) (β : ℝ → ℝ → ℝ) (θ : ℝ) : Measure ℝ := (E.valueLaw θ).map (β θ)

/-- The left inverse of a bidding function (footnote 7, p. 9):
`b_θ^{-1}(x) = inf {v ∈ I_θ : b_θ(v) ≥ x}`, with `inf ∅ = v_high θ`. -/
def leftInv (E : ValueFamily) (β : ℝ → ℝ → ℝ) (θ x : ℝ) : ℝ :=
  if ({v | v ∈ E.I θ ∧ x ≤ β θ v} : Set ℝ).Nonempty then sInf {v | v ∈ E.I θ ∧ x ≤ β θ v}
  else E.vhi θ

/-- A bidding function evaluated at a type `v`, extended to the upper endpoint (footnote 7):
`b_θ(v)` for `v < v_high θ`, and `b_θ(v_high θ) := lim_{v → v_high θ} b_θ(v) = sup_{I_θ} b_θ`
(possibly `+∞`) otherwise. Values in `EReal`. -/
def extBid (E : ValueFamily) (β : ℝ → ℝ → ℝ) (θ v : ℝ) : EReal :=
  if v < E.vhi θ then (β θ v : EReal) else sSup ((fun w => (β θ w : EReal)) '' E.I θ)

/-- The cdf `G(b) = G((-∞, b])` of a (finite) measure on `ℝ`. -/
def cdfOf (G : Measure ℝ) (b : ℝ) : ℝ := (G (Iic b)).toReal

/-- The right inverse of a cdf (footnote 9, p. 10): `G^{-1}(x) = sup {b ∈ supp G : G(b) ≤ x}`,
with `sup ∅ = 0`; the supremum is taken in `EReal`, so it is `+∞` when the set is unbounded. -/
def rightInv (G : Measure ℝ) (x : ℝ) : EReal :=
  if ({b | b ∈ G.support ∧ cdfOf G b ≤ x} : Set ℝ).Nonempty then
    sSup ((fun b : ℝ => (b : EReal)) '' {b | b ∈ G.support ∧ cdfOf G b ≤ x})
  else 0

/-- Lehmann's accuracy order (p. 10): `G = (G_θ)` is more accurate than `Ĝ = (Ĝ_θ)` if
`G_θ^{-1}(Ĝ_θ(b)) ≥ G_θ'^{-1}(Ĝ_θ'(b))` for all states `θ > θ'` in `Θ` and all bids `b ∈ ℝ_+`. -/
def MoreAccurate (Θ : Set ℝ) (G Ĝ : ℝ → Measure ℝ) : Prop :=
  ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → ∀ b : ℝ, 0 ≤ b →
    rightInv (G θ') (cdfOf (Ĝ θ') b) ≤ rightInv (G θ) (cdfOf (Ĝ θ) b)

/-- The likelihood-ratio order `μ ≤_lr ν` (Shaked and Shanthikumar 2007, Section 1.C), for laws
that need not have a Lebesgue density: there are densities `g, h` of `μ, ν` with respect to a
common measure `ρ` with `g(y) h(x) ≤ g(x) h(y)` for all `x ≤ y`. -/
def LRle (μ ν : Measure ℝ) : Prop :=
  ∃ (ρ : Measure ℝ) (g h : ℝ → ℝ≥0∞), Measurable g ∧ Measurable h ∧
    μ = ρ.withDensity g ∧ ν = ρ.withDensity h ∧ ∀ x y : ℝ, x ≤ y → g y * h x ≤ g x * h y

/-- A family of distributions `(G_θ)` satisfies the MLRP (p. 8, extended to laws without a
Lebesgue density): `G_θ' ≤_lr G_θ` for all `θ > θ'` in `Θ`. -/
def FamilyMLRP (Θ : Set ℝ) (G : ℝ → Measure ℝ) : Prop :=
  ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → LRle (G θ') (G θ)

/-- The density `ϕ_i(x)` of the `i`-th highest of `n` i.i.d. uniform draws on `[0,1]`
(Appendix A.2, p. 28), for the Lean rank `i` (paper rank `i + 1`):
`n! / ((n-1-i)! i!) · x^(n-1-i) (1-x)^i`. -/
def rankPhi (n : ℕ) (i : Fin n) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) / ((n - 1 - i.val).factorial * i.val.factorial) *
    x ^ (n - 1 - i.val) * (1 - x) ^ i.val

/-- The rank probability `p_i(x) = ϕ_i(x) / Σ_j ϕ_j(x)` (p. 28): the probability that a realized
quantile `x` is ranked `i`-th highest (Lean rank `i` = paper rank `i + 1`). -/
def rankProb (n : ℕ) (i : Fin n) (x : ℝ) : ℝ := rankPhi n i x / ∑ j, rankPhi n j x

/-- The expected payment of the rank-`i` bidder conditional on her value being `v` and her rank
being `i` (the paper's `E[ψ_i(b(x_(1)),…,b(x_(n))) | x_(i) = x]`, p. 29, in values instead of
quantiles): by the Markov property of order statistics the `i` higher values are i.i.d. `F_θ`
conditioned on `[v, ∞)`, the `n - 1 - i` lower values are i.i.d. `F_θ` conditioned on
`(-∞, v]`, independently; `ψ i` is symmetric, so the order of the coordinates is immaterial. -/
def condPay (E : ValueFamily) (n : ℕ) (ψ : Fin n → (Fin n → ℝ) → ℝ) (β : ℝ → ℝ) (θ : ℝ)
    (i : Fin n) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (ψ i (fun j => β (w j)))
    ∂(Measure.pi (fun j : Fin n =>
      if j < i then (E.valueLaw θ)[|Ici v]
      else if j = i then Measure.dirac v else (E.valueLaw θ)[|Iic v]))

end AuctionsExperiments


