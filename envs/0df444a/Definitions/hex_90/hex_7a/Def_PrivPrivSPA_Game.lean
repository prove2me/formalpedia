-- Prove2me | Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game
-- name    : PrivPrivSPA_Game
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:05:17.500433+00:00
-- url     : https://prove2.me/theorems/907a410e-f5be-5236-98ed-dd3a23a62e68
-- title:
--   Information structures, mixed strategies, payoffs, Bayes Nash and strict equilibrium, private private information
-- statement:
--   1. **Information structure** (p. 7): measurable signal spaces $S_i$ and a probability measure $\pi$ on $V^N\times\prod_i S_i$ whose value-marginal is $\lambda$.
--   2. **Strategies** (p. 7): Markov kernels $\sigma_i:S_i\to\Delta(\mathbb R)$; in the bid space when every $\sigma_i(\cdot\mid s_i)$ is carried by $B=[0,\bar v]$. **Bid restriction** (p. 9): for almost every own signal $s_i$, bids $b$ with posterior probability $\Pr[v_i\ge b\mid s_i]=0$ (sure to exceed the value) have probability $0$. The class $\Sigma_i$ = in the bid space and restricted.
--   3. **Payoffs** (p. 8): bids $b\sim\bigotimes_i\sigma_i(\cdot\mid s_i)$ given $s$ (footnote 9); $\mathrm{BS}_i=\mathbb E[\omega_i(b)(v_i-\mathrm{secmax}(b))]$, $\mathrm{BS}=\sum_i\mathrm{BS}_i$, $\mathrm{Rev}=\mathbb E[\mathrm{secmax}(b)]$, $\mathrm{WEL}(I,\sigma)=\mathbb E[\sum_i\omega_i(b)v_i]$.
--   4. **Equilibrium** (Definition 2.1): $\sigma\in\Sigma$ and $\mathrm{BS}_i(I,\sigma)\ge\mathrm{BS}_i(I,(\sigma_i^\dagger,\sigma_{-i}))$ for all $i$ and $\sigma_i^\dagger\in\Sigma_i$. The same over all strategies into $B$ (no restriction) is `IsBNEUnrestricted`. **Strict**: the inequality is strict for every $\sigma_i^\dagger\in\Sigma_i$ differing from $\sigma_i$ on a set of signals of positive probability.
--   5. **Efficiency** (p. 9): $\mathrm{WEL}(I,\sigma)=\overline{\mathrm{WEL}}$. **Private private** (Definition 2.2): the signals are mutually independent under $\pi$.
--   6. **Truthful bidding** for real signals: $\sigma_i(s_i)=\delta_{s_i}$ (projected onto $[0,\bar v]$).
--
--   **Formalization Note** Signal spaces are arbitrary measurable spaces in `Type`. The literal "all inequalities strict" is unsatisfiable ($\sigma_i^\dagger=\sigma_i$); the repair follows footnote 10 and the proof of Lemma 3.7. Truthful bidding projects the signal onto $[0,\bar v]$, which changes nothing when signals lie in the bid space.
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Section 2, pp. 7–9, Definitions 2.1 and 2.2

import Mathlib
import Definitions.hex_33.hex_12.Def_PrivPrivSPA_Prior

/-!
# Information structures, mixed strategies, payoffs and Bayes Nash equilibrium

Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*,
arXiv:2604.24530v2, Section 2 (pp. 7–9): information structure, strategies, `BS_i`, `Rev`,
Definition 2.1, `WEL(I,σ)`, efficiency, the bid restriction (p. 9) and Definition 2.2.

**Formalization Note.**
* An information structure `I = ((S_i), π)` has measurable signal spaces `S i : Type` (any
  measurable spaces in `Type`) and a probability measure `π` on `V^N × Π_i S_i` (values in
  `Fin N → ℝ`) whose value-marginal is the prior `λ` (`fst_eq`; "π is a joint distribution over
  value profiles and signal profiles" with the prior as value law).
* A (mixed) strategy of bidder `i` is a Markov kernel `S_i → Δ(ℝ)` (`MixedStrategy`). It is a
  strategy into the bid space `B = [0, v̄]` when every `κ s` is carried by `[0, v̄]`
  (`InBidSpace`).
* Bid restriction (p. 9): "each bidder never bids an amount which is sure to be strictly greater
  than her value". With `ownPosterior I i` the conditional law of `v_i` given `s_i` (a
  disintegration of the law of `(s_i, v_i)` under `π`), a bid `b` is sure to exceed the value
  after `s_i` when the posterior gives `v_i ≥ b` probability `0`; `BidRestricted` requires that
  such bids get probability `0`, for almost every signal `s_i`. `Admissible` = in the bid space
  and restricted: the class `Σ_i` (equilibrium strategies and deviations alike).
* Given the signal profile `s`, bids are drawn independently, `b ∼ ⊗_i σ_i(·|s_i)` (footnote 9):
  `bidLaw σ s`. `bidderSurplus`, `revenue`, `welfare` are the ex-ante expectations of p. 8;
  `surplus = Σ_i BS_i` is the aggregate bidders' surplus `BS`.
* `IsBNEIn adm σ`: every `σ_i` is in the class `adm i`, and no deviation in `adm i` raises
  `BS_i` (Definition 2.1). `IsBNE` uses the model's class `Admissible`; `IsBNEUnrestricted` uses
  all strategies into `[0, v̄]` (used only by the corrected Appendix H results).
* Strict equilibrium (Definition 2.1, "all the inequalities are strict"): read literally it is
  unsatisfiable (`σ†_i = σ_i`, or a deviation differing on a null set of signals). The repair,
  supported by footnote 10 ("each player's equilibrium action is a unique best response") and the
  proof of Lemma 3.7 (pp. 45–48), requires strict inequality for every admissible deviation that
  differs from `σ_i` on a set of signals of positive probability.
* Private private (Definition 2.2): the signal coordinates are mutually independent under `π`
  (the law of the signal profile is the product of its marginals).
* `truthful N v̄`: for real signals (`S i = ℝ`), `σ_i(s_i) = δ_{s_i}` (bidding one's signal),
  projected onto `[0, v̄]` so that it is a strategy into `B` after every real signal; it is
  `δ_{s_i}` whenever `s_i ∈ [0, v̄]`, which holds almost surely in every use.
-/

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

variable {N : ℕ}

/-- An information structure `I = ((S_i), π)` for the prior `P` (p. 7). -/
structure InfoStructure (P : SymPrior N) (S : Fin N → Type) [∀ i, MeasurableSpace (S i)] where
  /-- The joint law of the value profile and the signal profile. -/
  π : Measure ((Fin N → ℝ) × ((i : Fin N) → S i))
  isProb : IsProbabilityMeasure π
  /-- The value-marginal of `π` is the prior `λ`. -/
  fst_eq : π.map Prod.fst = P.law

attribute [instance] InfoStructure.isProb

/-- A mixed strategy on the signal space `X`: a Markov kernel from signals to bids. -/
structure MixedStrategy (X : Type) [MeasurableSpace X] where
  κ : Kernel X ℝ
  markov : IsMarkovKernel κ

attribute [instance] MixedStrategy.markov

variable {P : SymPrior N} {S : Fin N → Type} [∀ i, MeasurableSpace (S i)]

/-- The strategy bids in `B = [0, v̄]` after every signal. -/
def InBidSpace (vbar : ℝ) {X : Type} [MeasurableSpace X] (τ : MixedStrategy X) : Prop :=
  ∀ x, τ.κ x (Set.Icc 0 vbar)ᶜ = 0

/-- The law of bidder `i`'s signal under `π`. -/
noncomputable def InfoStructure.sigMarg (I : InfoStructure P S) (i : Fin N) : Measure (S i) :=
  I.π.map (fun p => p.2 i)

/-- The law of the signal profile under `π`. -/
noncomputable def InfoStructure.sigLaw (I : InfoStructure P S) : Measure ((i : Fin N) → S i) :=
  I.π.map Prod.snd

/-- Bidder `i`'s posterior on her own value given her own signal: the conditional kernel of the
law of `(s_i, v_i)` under `π`. -/
noncomputable def InfoStructure.ownPosterior (I : InfoStructure P S) (i : Fin N) :
    Kernel (S i) ℝ :=
  (I.π.map (fun p => (p.2 i, p.1 i))).condKernel

/-- The bid restriction (p. 9): for almost every own signal, bids that are sure to be strictly
greater than the bidder's value (posterior probability of `v_i ≥ b` equal to `0`) get
probability `0`. -/
def InfoStructure.BidRestricted (I : InfoStructure P S) (i : Fin N)
    (τ : MixedStrategy (S i)) : Prop :=
  ∀ᵐ t ∂(I.sigMarg i), τ.κ t {b : ℝ | I.ownPosterior i t (Set.Ici b) = 0} = 0

/-- The model's strategy class `Σ_i`: strategies into `[0, v̄]` obeying the bid restriction. -/
def InfoStructure.Admissible (I : InfoStructure P S) (i : Fin N)
    (τ : MixedStrategy (S i)) : Prop :=
  InBidSpace P.vbar τ ∧ I.BidRestricted i τ

/-- Bids are drawn independently given the signal profile: `b ∼ ⊗_i σ_i(·|s_i)` (footnote 9). -/
noncomputable def bidLaw (σ : (i : Fin N) → MixedStrategy (S i)) (s : (i : Fin N) → S i) :
    Measure (Fin N → ℝ) :=
  Measure.pi (fun i => (σ i).κ (s i))

/-- `BS_i(I, σ) = E_{(v,s)∼π} E_{b∼σ(·|s)}[ω_i(b)(v_i − secmax(b))]` (p. 8). -/
noncomputable def InfoStructure.bidderSurplus (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) (i : Fin N) : ℝ :=
  ∫ p, ∫ b, alloc b i * (p.1 i - secmax b) ∂(bidLaw σ p.2) ∂I.π

/-- The (aggregate) bidders' surplus `BS(I, σ) = Σ_i BS_i(I, σ)`. -/
noncomputable def InfoStructure.surplus (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) : ℝ :=
  ∑ i, I.bidderSurplus σ i

/-- `Rev(I, σ) = E_{(v,s)∼π} E_{b∼σ(·|s)}[secmax(b)]` (p. 8). -/
noncomputable def InfoStructure.revenue (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) : ℝ :=
  ∫ p, ∫ b, secmax b ∂(bidLaw σ p.2) ∂I.π

/-- `WEL(I, σ) = E_{(v,s)∼π} E_{b∼σ(·|s)}[Σ_i ω_i(b) v_i]` (p. 8). -/
noncomputable def InfoStructure.welfare (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) : ℝ :=
  ∫ p, ∫ b, ∑ i, alloc b i * p.1 i ∂(bidLaw σ p.2) ∂I.π

/-- Bayes Nash equilibrium within a strategy class `adm` (Definition 2.1). -/
def InfoStructure.IsBNEIn (I : InfoStructure P S)
    (adm : (i : Fin N) → MixedStrategy (S i) → Prop)
    (σ : (i : Fin N) → MixedStrategy (S i)) : Prop :=
  (∀ i, adm i (σ i)) ∧
    ∀ i (τ : MixedStrategy (S i)), adm i τ →
      I.bidderSurplus (Function.update σ i τ) i ≤ I.bidderSurplus σ i

/-- Bayes Nash equilibrium of the model (Definition 2.1 with the p. 9 strategy class `Σ_i`). -/
def InfoStructure.IsBNE (I : InfoStructure P S) (σ : (i : Fin N) → MixedStrategy (S i)) :
    Prop :=
  I.IsBNEIn I.Admissible σ

/-- Bayes Nash equilibrium over all strategies into `[0, v̄]` (no p. 9 restriction). -/
def InfoStructure.IsBNEUnrestricted (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) : Prop :=
  I.IsBNEIn (fun _ => InBidSpace P.vbar) σ

/-- Strict equilibrium (Definition 2.1, repaired): an equilibrium in which every admissible
deviation that differs from `σ_i` on a set of signals of positive probability is strictly
worse. -/
def InfoStructure.IsStrictBNE (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) : Prop :=
  I.IsBNE σ ∧
    ∀ i (τ : MixedStrategy (S i)), I.Admissible i τ →
      ¬ (∀ᵐ t ∂(I.sigMarg i), τ.κ t = (σ i).κ t) →
        I.bidderSurplus (Function.update σ i τ) i < I.bidderSurplus σ i

/-- Efficiency (p. 9): `WEL(I, σ) = WEL̄`. -/
def InfoStructure.IsEfficient (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) : Prop :=
  I.welfare σ = P.welMax

/-- Private private information (Definition 2.2): the signals are mutually independent, i.e.
the law of the signal profile is the product of the bidders' signal laws. -/
def InfoStructure.IsPrivatePrivate (I : InfoStructure P S) : Prop :=
  iIndepFun (fun i (p : (Fin N → ℝ) × ((j : Fin N) → S j)) => p.2 i) I.π

/-- Information structures with real signals, `S_i = ℝ` for every bidder. -/
abbrev RealInfo (P : SymPrior N) := InfoStructure P (fun _ : Fin N => ℝ)

/-- Truthful bidding `σ_i(s_i) = s_i` for real signals, as a strategy into `B = [0, v̄]`: the
bid is the signal projected onto `[0, v̄]`, which is the signal itself whenever the signal lies
in the bid space (every structure to which truthful bidding is applied has its signals in
`[0, v̄]` almost surely). -/
noncomputable def truthful (N : ℕ) (vbar : ℝ) :
    (i : Fin N) → MixedStrategy ((fun _ : Fin N => ℝ) i) :=
  fun _ => ⟨Kernel.deterministic (fun x : ℝ => max 0 (min x vbar))
    ((measurable_const.max (measurable_id.min measurable_const))), inferInstance⟩

end PrivPrivSPA


