-- Prove2me | Definitions.hex_01.hex_6b.Def_PayPersuade_Uniform
-- name    : PayPersuade_Uniform
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:34.770258+00:00
-- url     : https://prove2.me/theorems/016b93fa-99f1-5565-a7a8-9605e95be523
-- title:
--   Definitions 5–9: strict value of full information, the effectiveness ratio and E(k), strict sequencing, nontriviality, incentivizability, smooth concave games
-- statement:
--   Definition 5 (full information is strictly optimal for Receiver): E_μ[max_a u(a,θ)] > max_a E_μ[u(a,θ)] for every non-degenerate μ. Definition 6: the effectiveness ratio E(μ) = (E_μ[v(a*(δ_θ,0),θ)] − max_{a′} E_μ[v(a′,θ)]) / (E_μ[max_a u(a,θ)] − max_a E_μ[u(a,θ)]), with v(a*(δ_θ,0),θ) the Sender-preferred value over Receiver's full-information best replies, and E(k) = {μ non-degenerate : E(μ) > −k}. Definition 7 (strict sequencing): every maximizer in F(0, μ₀) has u′ > 0 with positive probability. Definition 8: nontrivial means V′₊(0, μ₀) > −k; incentivizable means every maximizer in F(0, μ₀) recommends a non-myopic action with positive probability. Definition 9 (smooth concave games on compact intervals): u and v jointly C² and strictly concave in a, an interior first-order point a*(μ) for every μ, and a nonzero Sender bias at it. Also defined: mixtures of beliefs.
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, §5, pp. 18–21

import Definitions.hex_2f.hex_8e.Def_PayPersuade_Recursive
set_option linter.unusedSectionVars false

/-!
# Uniform properties of optimal contracts (arXiv:2503.06007v6, §5, pp. 17–21)

Definitions 5–9: strict optimality of full information, the effectiveness ratio `E(μ)` and the
region `E(k)`, strict sequencing, nontriviality, incentivizability, and smooth concave games.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PayPersuade

variable {Θ A S : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace S]

/-- A belief is degenerate if it is a point mass (`|supp μ| = 1`). -/
def IsDegenerate (μ : Belief Θ) : Prop := ∃ θ : Θ, (μ : Measure Θ) = Measure.dirac θ

/-- The mixture `t μ + (1 - t) μ'` of two beliefs. -/
noncomputable def mixBelief (t : unitInterval) (μ μ' : Belief Θ) : Belief Θ :=
  ⟨ENNReal.ofReal t • (μ : Measure Θ) + ENNReal.ofReal (1 - t) • (μ' : Measure Θ), ⟨by
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add t.2.1 (by linarith [t.2.2])]
    simp⟩⟩

namespace Env

variable (E : Env Θ A S)

/-- Definition 5: full information is strictly optimal for Receiver: for every nondegenerate
`μ`, `E_μ[max_a u(a, θ)] > max_a E_μ[u(a, θ)]`. -/
def FullInfoStrictlyOptimal : Prop :=
  ∀ μ : Belief Θ, ¬ IsDegenerate μ →
    E.staticValue μ < ∫ θ, (⨆ a : A, E.u a θ) ∂(μ : Measure Θ)

/-- `v(a*(δ_θ, 0), θ)`: Sender's payoff at state `θ` from the Sender-preferred selection
`a*(δ_θ, 0)` of Receiver's full-information best replies (p. 18). -/
noncomputable def senderPreferredFI (θ : Θ) : ℝ :=
  sSup ((fun a => E.v a θ) '' {a | ∀ a', E.u a' θ ≤ E.u a θ})

/-- Definition 6: the effectiveness ratio
`E(μ) = min_{a'} E_μ[v(a*(δ_θ,0),θ) - v(a',θ)] / E_μ[u(a*(δ_θ,0),θ) - u(a*(μ),θ)]`.
The minimum over `a'` of the numerator is `E_μ[v(a*(δ_θ,0),θ)] - max_{a'} E_μ[v(a',θ)]`
(attained since `A` is compact and `v` continuous), and the denominator equals
`E_μ[max_a u(a,θ)] - max_a E_μ[u(a,θ)]`, which is positive under Definition 5. -/
noncomputable def effectivenessRatio (μ : Belief Θ) : ℝ :=
  (∫ θ, E.senderPreferredFI θ ∂(μ : Measure Θ) - ⨆ a' : A, E.expV μ a') /
    (∫ θ, (⨆ a : A, E.u a θ) ∂(μ : Measure Θ) - E.staticValue μ)

/-- `E(k) = {μ : |supp μ| ≥ 2 and E(μ) > -k}` (p. 18), for a transfer cost `k`. -/
def effectivenessRegion (k : ℝ) : Set (Belief Θ) :=
  {μ | ¬ IsDegenerate μ ∧ -k < E.effectivenessRatio μ}

end Env

section FE

variable [Nonempty A] [MeasurableEq A] (E : Env Θ A S) (μ₀ : Belief Θ)

/-- `F(0, μ₀)`: maximizers of (FE) at promise `0`, with the Pareto frontier `V` given by the
sequential value (equal to the (FE) solution by Lemma 1 (1)). -/
def feMaximizersAtZero : Set (FEChoice Θ A S) := E.maximizers (seqValue E) 0 μ₀

/-- `V'_+(0, μ₀)`: the right derivative of the Pareto frontier at promise `0`. -/
noncomputable def frontierSlopeAtZero : ℝ := rightDeriv (fun ū => seqValue E (ū, μ₀)) 0

/-- Definition 7: transfers are strictly sequenced at `μ₀` if every maximizer in `F(0, μ₀)`
promises `u'(μ, a) > 0` with positive probability. -/
def StrictlySequenced : Prop :=
  ∀ p ∈ feMaximizersAtZero E μ₀, 0 < p.jointLaw E {z | 0 < p.u' (z.1.1, z.1.2, z.2)}

/-- Definition 8 (first part): primitives are nontrivial at `μ₀` if `V'_+(0, μ₀) > -k`. -/
def Nontrivial : Prop := -E.k < frontierSlopeAtZero E μ₀

/-- Definition 8 (second part): primitives are incentivizable at `μ₀` if every maximizer in
`F(0, μ₀)` recommends a non-myopic action `a ∉ argmax_{a'} E_μ[u(a', θ)]` with positive
probability. -/
def Incentivizable : Prop :=
  ∀ p ∈ feMaximizersAtZero E μ₀, 0 < p.recLaw {z | E.expU z.1 z.2 < E.staticValue z.1}

end FE

/-- Definition 9: `U, V : ℝ → ℝ → ℝ` (payoffs `u(a, θ)`, `v(a, θ)`) form a smooth concave game on
the compact intervals `A = [a₁, a₂]`, `Θ = [θ₁, θ₂]`:
(1) jointly `C²` and strictly concave in `a` for each fixed `θ`;
(2) for every belief `μ` there is an interior `a*(μ)` with `∂/∂a E_μ[u(a*(μ), θ)] = 0`;
(3) `∂/∂a E_μ[v(a*(μ), θ)] ≠ 0` for every `μ` (at the interior critical point). -/
def IsSmoothConcaveGame (a₁ a₂ θ₁ θ₂ : ℝ) (U V : ℝ → ℝ → ℝ) : Prop :=
  a₁ < a₂ ∧ θ₁ ≤ θ₂ ∧
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => U p.1 p.2) (Icc a₁ a₂ ×ˢ Icc θ₁ θ₂) ∧
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => V p.1 p.2) (Icc a₁ a₂ ×ˢ Icc θ₁ θ₂) ∧
  (∀ θ ∈ Icc θ₁ θ₂, StrictConcaveOn ℝ (Icc a₁ a₂) (fun a => U a θ) ∧
    StrictConcaveOn ℝ (Icc a₁ a₂) (fun a => V a θ)) ∧
  (∀ μ : Belief (Icc θ₁ θ₂), ∃ a ∈ Ioo a₁ a₂,
    deriv (fun a' => ∫ θ, U a' (θ : ℝ) ∂(μ : Measure (Icc θ₁ θ₂))) a = 0) ∧
  (∀ μ : Belief (Icc θ₁ θ₂), ∀ a ∈ Ioo a₁ a₂,
    deriv (fun a' => ∫ θ, U a' (θ : ℝ) ∂(μ : Measure (Icc θ₁ θ₂))) a = 0 →
    deriv (fun a' => ∫ θ, V a' (θ : ℝ) ∂(μ : Measure (Icc θ₁ θ₂))) a ≠ 0)

end PayPersuade


