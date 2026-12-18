-- Prove2me | Definitions.hex_81.hex_88.Def_AuctionsExperiments_ImperfectObs
-- name    : AuctionsExperiments_ImperfectObs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:04.587783+00:00
-- url     : https://prove2.me/theorems/81883111-b02d-5101-bf8a-1f22172a2531
-- title:
--   Section 5.2, p. 25 — imperfect state observation: public signal ξ, private signals, equilibria, bid distributions
-- statement:
--   The setting of Section 5.2: $(\theta,\xi,v_1,\dots,v_n)$ has a joint Lebesgue density $p$, symmetric in $v$; conditional on the public signal $\xi$ the private signals are i.i.d. with a density $f_\xi$ continuous and strictly positive on $(\underline v_\xi,\overline v_\xi)$, $I_\xi=[\underline v_\xi,\overline v_\xi)\subseteq\mathbb R_+$ (expressed as $\int p(\theta,\xi,v)\,d\theta=g(\xi)\prod_if_\xi(v_i)$); buyer $i$'s value is $u(\xi,v_i,v_{-i})$, continuous, strictly increasing in $v_i$, increasing and symmetric in $v_{-i}$. The states are those with positive finite marginal density; the prior is the $\theta$-marginal. A symmetric monotone equilibrium $(b_\xi)$ is one at every $\xi$ (the buyers know $\xi$). $G_\theta$ is the conditional law of one bid $b_\xi(v_1)$ given $\theta$; the joint laws of $(\theta,\xi,b_1,\dots,b_n)$, of $(\theta,\xi,b_\xi(v_1))$ and the conditional law of selected bid order statistics are defined from $p$.
-- source:
--   arXiv:2609.21168v1, Section 5.2, pp. 25-26; Online Appendix B.2, p. 3 (PDF 48)

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace AuctionsExperiments

/-! Imperfect state observation (Section 5.2, pp. 25-26, of arXiv:2609.21168v1). Buyers observe
a common public signal `ξ ∈ ℝ` and private signals `v_i ∈ ℝ_+`; buyer `i`'s value is
`u(ξ, v_i, v_{-i})`; the decision maker observes bids, not `ξ`. -/

/-- The setting of Section 5.2 (p. 25) with `n` buyers.
* `p θ ξ v` is a joint (Lebesgue) density of `(θ, ξ, v_1, …, v_n)`, symmetric in `v`.
* Conditional on `ξ`, the private signals are i.i.d. with density `sig.f ξ`, continuous and
  strictly positive on `(v_low ξ, v_high ξ)` (the family `sig`, indexed by the signal values
  `ξ ∈ sig.Θ`): `∫ p(θ, ξ, v) dθ = g(ξ) ∏_i f_ξ(v_i)`, `g` the density of `ξ`, which vanishes
  outside `sig.Θ`.
* `u ξ w` is the value of a buyer with own private signal `w 0` and opponents' signals
  `w 1, …, w (n-1)` when the public signal is `ξ`: continuous, nonnegative, strictly increasing
  in the own signal, increasing and symmetric in the others' signals. -/
structure ImperfectObs (n : ℕ) [NeZero n] where
  /-- the conditional distributions `F_ξ` of a private signal given `ξ ∈ sig.Θ` -/
  sig : ValueFamily
  /-- the joint density `p(θ, ξ, v)` -/
  p : ℝ → ℝ → (Fin n → ℝ) → ℝ≥0∞
  p_measurable : Measurable (fun z : ℝ × ℝ × (Fin n → ℝ) => p z.1 z.2.1 z.2.2)
  p_total : ∫⁻ z : ℝ × ℝ × (Fin n → ℝ), p z.1 z.2.1 z.2.2 = 1
  p_symm : ∀ (θ ξ : ℝ) (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), p θ ξ (v ∘ σ) = p θ ξ v
  /-- the density of the public signal `ξ` -/
  g : ℝ → ℝ≥0∞
  g_zero : ∀ ξ ∉ sig.Θ, g ξ = 0
  cond_iid : ∀ (ξ : ℝ) (v : Fin n → ℝ),
    ∫⁻ θ, p θ ξ v = g ξ * ∏ i, ENNReal.ofReal (sig.f ξ (v i))
  /-- the valuation `u(ξ, v_i, v_{-i})`, own signal at coordinate `0` -/
  u : ℝ → (Fin n → ℝ) → ℝ
  u_continuousOn : ContinuousOn (fun z : ℝ × (Fin n → ℝ) => u z.1 z.2)
    (univ ×ˢ Set.pi univ fun _ => Ici 0)
  u_nonneg : ∀ (ξ : ℝ) (w : Fin n → ℝ), (∀ j, 0 ≤ w j) → 0 ≤ u ξ w
  u_strictMono_own : ∀ (ξ : ℝ) (w : Fin n → ℝ), (∀ j, 0 ≤ w j) → ∀ t : ℝ, w 0 < t →
    u ξ w < u ξ (Function.update w 0 t)
  u_mono_others : ∀ (ξ : ℝ) (w w' : Fin n → ℝ), (∀ j, 0 ≤ w j) → w 0 = w' 0 → w ≤ w' →
    u ξ w ≤ u ξ w'
  u_symm_others : ∀ (ξ : ℝ) (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), σ 0 = 0 →
    u ξ (w ∘ σ) = u ξ w

namespace ImperfectObs

variable {n : ℕ} [NeZero n] (S : ImperfectObs n)

/-- The joint law of `(θ, ξ, v)`. -/
def jointLaw : Measure (ℝ × ℝ × (Fin n → ℝ)) :=
  volume.withDensity (fun z => S.p z.1 z.2.1 z.2.2)

/-- The marginal density of the state `θ`. -/
def margθ (θ : ℝ) : ℝ≥0∞ := ∫⁻ y : ℝ × (Fin n → ℝ), S.p θ y.1 y.2

/-- The prior `q0` of `θ`: the `θ`-marginal of the joint law. -/
def prior : Measure ℝ := volume.withDensity S.margθ

/-- The states at which the conditional law given `θ` is defined: `0 < g(θ) < ∞`. -/
def Θ : Set ℝ := {θ | 0 < S.margθ θ ∧ S.margθ θ < ⊤}

/-- The conditional law of `(ξ, v)` given the state `θ`. -/
def condLaw (θ : ℝ) : Measure (ℝ × (Fin n → ℝ)) :=
  (S.margθ θ)⁻¹ • volume.withDensity (fun y : ℝ × (Fin n → ℝ) => S.p θ y.1 y.2)

/-- A symmetric monotone (in `v_i`) equilibrium `(β ξ)` of the standard auction `ψ` (p. 25):
at every public signal `ξ ∈ sig.Θ` the buyers face i.i.d. private signals `F_ξ` with
valuation `u(ξ, ·)`, and `β ξ` is a symmetric monotone equilibrium. -/
def IsEq (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ ξ ∈ S.sig.Θ, IsSymMonoEqAt (standardMech ψ tb 1)
    (fun i w => S.u ξ (w ∘ Equiv.swap 0 i))
    (fun i v => iidGiven (S.sig.valueLaw ξ) i v) (S.sig.I ξ) (β ξ)

/-- The bid distribution `G_θ` (p. 26): the conditional law of one bid `β ξ (v_1)` given `θ`. -/
def bidLaw (β : ℝ → ℝ → ℝ) (θ : ℝ) : Measure ℝ :=
  (S.condLaw θ).map (fun y => β y.1 (y.2 0))

/-- The joint law of `(θ, ξ, b_1, …, b_n)` with `b_i = β ξ (v_i)`. -/
def jointBids (β : ℝ → ℝ → ℝ) : Measure (Fin (n + 2) → ℝ) :=
  S.jointLaw.map (fun z => (Fin.cons z.1 (Fin.cons z.2.1 (fun i => β z.2.1 (z.2.2 i)))
    : Fin (n + 2) → ℝ))

/-- The joint law of `(θ, ξ, β ξ (v))` for a single bidder's signal `v = v_1`. -/
def jointOneBid (β : ℝ → ℝ → ℝ) : Measure (Fin 3 → ℝ) :=
  S.jointLaw.map (fun z => ![z.1, z.2.1, β z.2.1 (z.2.2 0)])

/-- Partial bid observation (Online Appendix B.2, p. 3): the conditional law given `θ` of the
order statistics `(b_(k))_{k ∈ K}` of the bids (Lean rank `k` = paper rank `k + 1`). -/
def orderLaw (β : ℝ → ℝ → ℝ) (K : Finset (Fin n)) (θ : ℝ) : Measure (K → ℝ) :=
  (S.condLaw θ).map (fun y k => orderStat (fun i => β y.1 (y.2 i)) (k.1.val + 1))

end ImperfectObs

end AuctionsExperiments


