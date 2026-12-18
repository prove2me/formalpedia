-- Prove2me | Definitions.hex_34.hex_31.Def_AuctionsExperiments_Correlated
-- name    : AuctionsExperiments_Correlated
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:08.889628+00:00
-- url     : https://prove2.me/theorems/3431a581-36f6-51e2-a822-d5e2ba95c764
-- title:
--   Section 5.3, pp. 26-27 — correlated values: affiliated joint density, equilibria, bid distributions
-- statement:
--   The correlated-value setting of Section 5.3: $(\theta,v_1,\dots,v_n)$ has an affiliated joint Lebesgue density $p$; on the state space $\Theta$ (positive finite marginal) the types are exchangeable given $\theta$ with a continuously differentiable joint density, strictly positive on $I_\theta^n$ and zero off it, $I_\theta=[\underline v_\theta,\overline v_\theta)\subseteq\mathbb R_+$; the valuation $u$ is as in Section 5.1, continuously differentiable with $\partial_1u\ge\kappa>0$. Equilibria use the conditional law of the type profile given $\theta$ and $v_i=v$; $G_\theta$ is the conditional law of one bid given $\theta$; the joint law of $(\theta,b_1,\dots,b_n)$ and the conditional law of selected bid order statistics are defined from $p$.
-- source:
--   arXiv:2609.21168v1, Section 5.3, pp. 26-27; Online Appendix B.2, p. 3 (PDF 48)

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_9d.hex_97.Def_AuctionsExperiments_Interdep

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace AuctionsExperiments

/-! Correlated values (Section 5.3, pp. 26-27, of arXiv:2609.21168v1). -/

/-- The correlated-value setting of Section 5.3 (p. 26) with `n` buyers:
* `p θ v` is a joint (Lebesgue) density of `(θ, v_1, …, v_n)`, affiliated (MTP₂ on
  `ℝ × ℝ^n`);
* `Θ` is the set of states with positive (finite) marginal density, and the marginal vanishes
  off `Θ`;
* given `θ ∈ Θ`, `v` is exchangeable with a continuously differentiable joint density, strictly
  positive on its support `I_θ^n`, `I_θ = [v_low θ, v_high θ) ⊆ ℝ_+`;
* the valuation `U` is as in Section 5.1, continuously differentiable with `∂₁u ≥ κ > 0`. -/
structure CorrelatedValues (n : ℕ) [NeZero n] where
  /-- the joint density `p(θ, v)` -/
  p : ℝ → (Fin n → ℝ) → ℝ≥0∞
  p_measurable : Measurable (fun z : ℝ × (Fin n → ℝ) => p z.1 z.2)
  p_total : ∫⁻ z : ℝ × (Fin n → ℝ), p z.1 z.2 = 1
  p_affiliated : ∀ (θ θ' : ℝ) (v v' : Fin n → ℝ),
    p θ v * p θ' v' ≤ p (max θ θ') (v ⊔ v') * p (min θ θ') (v ⊓ v')
  /-- the state space -/
  Θ : Set ℝ
  measurableSet_Θ : MeasurableSet Θ
  marg_pos : ∀ θ ∈ Θ, 0 < ∫⁻ v, p θ v ∧ ∫⁻ v, p θ v < ⊤
  marg_zero : ∀ θ ∉ Θ, ∫⁻ v, p θ v = 0
  /-- lower endpoint of `I_θ` -/
  vlo : ℝ → ℝ
  /-- upper endpoint of `I_θ` -/
  vhi : ℝ → ℝ
  vlo_nonneg : ∀ θ ∈ Θ, 0 ≤ vlo θ
  vlo_lt_vhi : ∀ θ ∈ Θ, vlo θ < vhi θ
  p_exch : ∀ (θ : ℝ) (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), p θ (v ∘ σ) = p θ v
  p_pos : ∀ θ ∈ Θ, ∀ v : Fin n → ℝ, (∀ i, v i ∈ Ico (vlo θ) (vhi θ)) → 0 < p θ v
  p_zero : ∀ θ ∈ Θ, ∀ v : Fin n → ℝ, (∃ i, v i ∉ Ico (vlo θ) (vhi θ)) → p θ v = 0
  p_finite : ∀ (θ : ℝ) (v : Fin n → ℝ), p θ v < ⊤
  p_contDiff : ∀ θ ∈ Θ, ContDiffOn ℝ 1 (fun v => (p θ v).toReal)
    (Set.pi univ fun _ => Ico (vlo θ) (vhi θ))
  /-- the valuation `u(v_i, v_{-i})` -/
  U : Valuation n
  u_contDiff : ContDiff ℝ 1 U.u
  /-- the lower bound `κ` on `∂₁u` -/
  κ : ℝ
  κ_pos : 0 < κ
  u_deriv : ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → κ ≤ fderiv ℝ U.u w (Pi.single 0 1)

namespace CorrelatedValues

variable {n : ℕ} [NeZero n] (C : CorrelatedValues n)

/-- The marginal density of `θ`. -/
def margθ (θ : ℝ) : ℝ≥0∞ := ∫⁻ v, C.p θ v

/-- The prior `q0` of `θ`: the `θ`-marginal of the joint law. -/
def prior : Measure ℝ := volume.withDensity C.margθ

/-- The type interval `I_θ`. -/
def I (θ : ℝ) : Set ℝ := Ico (C.vlo θ) (C.vhi θ)

/-- The conditional law of the type profile given `θ` and `v_i = v`: coordinate `i` equals `v`,
the others have the (normalized) conditional density `p(θ, v_{-i}, v_i = v)`. -/
def condGiven (θ : ℝ) (i : Fin n) (v : ℝ) : Measure (Fin n → ℝ) :=
  (∫⁻ w, C.p θ w ∂(Measure.pi (Function.update (fun _ : Fin n => (volume : Measure ℝ)) i
      (Measure.dirac v))))⁻¹ •
    (Measure.pi (Function.update (fun _ : Fin n => (volume : Measure ℝ)) i
      (Measure.dirac v))).withDensity (C.p θ)

/-- A symmetric monotone equilibrium `(β θ)` of the standard auction `ψ` in the correlated
setting: at each `θ ∈ Θ`, `β θ` is a symmetric monotone equilibrium with the valuation `U` and the
conditional type laws `condGiven θ`. -/
def IsEq (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ∈ C.Θ, IsSymMonoEqAt (standardMech ψ tb 1) C.U.val (C.condGiven θ) (C.I θ) (β θ)

/-- The bid distribution `G_θ`: the conditional law of one bid `β θ (v_1)` given `θ`. -/
def bidLaw (β : ℝ → ℝ → ℝ) (θ : ℝ) : Measure ℝ :=
  ((C.margθ θ)⁻¹ • volume.withDensity (C.p θ)).map (fun v => β θ (v 0))

/-- The joint law of `(θ, β θ (v_1), …, β θ (v_n))`. -/
def jointBids (β : ℝ → ℝ → ℝ) : Measure (Fin (n + 1) → ℝ) :=
  (volume.withDensity (fun z : ℝ × (Fin n → ℝ) => C.p z.1 z.2)).map
    (fun z => (Fin.cons z.1 (fun i => β z.1 (z.2 i)) : Fin (n + 1) → ℝ))

/-- Partial bid observation (Online Appendix B.2, p. 3): the conditional law given `θ` of the
order statistics `(b_(k))_{k ∈ K}` of the bids (Lean rank `k` = paper rank `k + 1`). -/
def orderLaw (β : ℝ → ℝ → ℝ) (K : Finset (Fin n)) (θ : ℝ) : Measure (K → ℝ) :=
  ((C.margθ θ)⁻¹ • volume.withDensity (C.p θ)).map
    (fun v k => orderStat (fun i => β θ (v i)) (k.1.val + 1))

end CorrelatedValues

end AuctionsExperiments


