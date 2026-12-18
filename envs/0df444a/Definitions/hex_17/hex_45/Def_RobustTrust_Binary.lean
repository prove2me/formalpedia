-- Prove2me | Definitions.hex_17.hex_45.Def_RobustTrust_Binary
-- name    : RobustTrust_Binary
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:26.518196+00:00
-- url     : https://prove2.me/theorems/1745e09d-9f0c-56a3-9dc0-87e61a0ffc5f
-- title:
--   Section 4: binary beliefs, U'', the cutoff b (7), the Section 4 setting, trust intervals, equations (8)–(9), Ψ₁, Ψ₂, the rectangle D, optimal trust intervals, Definition 4
-- statement:
--   Binary state $\Omega=\{0,1\}$ (`Fin 2`); a belief is $x\in[0,1]$, the probability of $\omega=1$. $U(x)$ is the indirect utility and $U''$ its second derivative within $[0,1]$. $b(\underline\mu,\bar\mu)=\int_{\underline\mu}^{\bar\mu}xU''/\int_{\underline\mu}^{\bar\mu}U''$, with $b(\mu,\mu)=\mu$. The Section 4 setting: admissible regular problem, $U\in C^2[0,1]$ with $U''>0$ on $(0,1)$, and $\tau$ with a strictly positive continuous density on $[0,1]$. The trust interval $[\underline\mu,\bar\mu]$; equations (8)–(9) (nonzero denominators); $\Psi_1,\Psi_2$; $D=[0,\mu_0]\times[\mu_0,1]$. $[\underline\mu,\bar\mu]$ is the optimal trust interval at $\alpha$ if some optimal strategy is a TRS with it and every optimal strategy is equivalent to such a TRS. $U_1$ is less information-sensitive at higher beliefs than $U_2$ if $U_1''/U_2''$ is (weakly) decreasing, written $U_1''(y)U_2''(x)\le U_1''(x)U_2''(y)$ for $0\le x\le y\le1$.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 4, pp. 24–27 (PDF 25–28), eqs. (7)–(9), Definition 4; proof of Proposition 1, pp. 62–63 (PDF 63–64)

import Mathlib
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable

open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- The binary-state belief with probability `x` of the state `ω = 1` (arXiv:2602.09490v3,
Section 4, p. 24 (PDF 25): "with slight abuse of notation, let `μ ∈ [0, 1]` denote the
probability of state `ω = 1`"); the state space is `Fin 2 = {0, 1}`.

**Formalization Note.** Only applied to `x ∈ [0, 1]`; `x` is clamped to `[0, 1]` so that the map
is total. -/
def binBelief (x : ℝ) : Belief (Fin 2) :=
  ⟨![1 - max 0 (min x 1), max 0 (min x 1)], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sub_nonneg]
        exact max_le zero_le_one (min_le_right _ _)
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact le_max_left _ _
    · simp [Fin.sum_univ_two]⟩

/-- The binary-state indirect utility `U(μ)` as a function of `μ ∈ [0, 1]` (arXiv:2602.09490v3,
Section 4, p. 25 (PDF 26)). -/
noncomputable def binU (D : DecisionProblem (Fin 2)) (x : ℝ) : ℝ := indirectU D (binBelief x)

/-- The second derivative `U''` of a function on `[0, 1]`, taken within `[0, 1]` (one-sided at
the endpoints), as in "twice (continuously) differentiable on `[0, 1]`" (arXiv:2602.09490v3,
Section 4, p. 25 (PDF 26); Lemma 8, p. 65 (PDF 66)). -/
noncomputable def secondDeriv (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin (derivWithin U (Icc 0 1)) (Icc 0 1) x

/-- The cutoff `b(μ̲, μ̄) = ∫_{μ̲}^{μ̄} x U''(x) dx / ∫_{μ̲}^{μ̄} U''(x) dx` (arXiv:2602.09490v3,
equation (7), p. 25 (PDF 26)), as a function of `V = U''`.

**Formalization Note.** At `μ̲ = μ̄` the quotient is `0/0`; the value is the continuous extension
`b(μ, μ) = μ`, which the paper uses there (Appendix A.7, p. 64 (PDF 65): "using the continuous
extension of `b`"). It is only applied with `μ̲ ≤ μ̄`. -/
noncomputable def cutoffB (V : ℝ → ℝ) (lo hi : ℝ) : ℝ :=
  if lo < hi then (∫ x in lo..hi, x * V x) / (∫ x in lo..hi, V x) else lo

/-- The mean `∫_0^1 x τ(x) dx` of the adviser's posterior; by Bayes-plausibility it is the prior
`μ₀` (arXiv:2602.09490v3, Section 4, p. 24 (PDF 25)). -/
noncomputable def binPrior (dens : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x * dens x

/-- The distribution of the adviser's posterior with density `τ` on `M = [0, 1]`
(arXiv:2602.09490v3, Section 4, p. 24 (PDF 25)), as a measure on binary beliefs. -/
noncomputable def binTau (dens : ℝ → ℝ) : Measure (Belief (Fin 2)) :=
  ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (dens x))).map binBelief

/-- The standing assumptions of Section 4 (arXiv:2602.09490v3, pp. 24–25 (PDF 25–26)): binary
state `Ω = {0, 1}`; the adviser's posterior has a strictly positive, continuous probability
density `τ` on `M = [0, 1]`; the agent's decision problem is admissible and regular; and its
indirect utility `U(μ)` is twice continuously differentiable on `[0, 1]` with `U''(μ) > 0` for
all `μ ∈ (0, 1)`. -/
def IsBinarySetting (D : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2)))
    (dens : ℝ → ℝ) : Prop :=
  D.IsAdmissible ∧ ContinuousOn dens (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 < dens x) ∧
    ∫ x in (0 : ℝ)..1, dens x = 1 ∧ τ = binTau dens ∧ IsRegular D ∧
    ContDiffOn ℝ 2 (binU D) (Icc 0 1) ∧ ∀ x ∈ Ioo (0 : ℝ) 1, 0 < secondDeriv (binU D) x

/-- The interval trust region `T = [μ̲, μ̄]` of binary beliefs (arXiv:2602.09490v3, Section 4,
p. 25 (PDF 26)). -/
def trustInterval (lo hi : ℝ) : Set (Belief (Fin 2)) := {m | m.1 1 ∈ Icc lo hi}

/-- Equation (8) (arXiv:2602.09490v3, p. 26 (PDF 27)), with `V = U''`, `dens = τ`, `b = b(μ̲, μ̄)`:
`[α ∫_0^{μ̲} μτ + (1−α) ∫_b^1 μτ] / [α ∫_0^{μ̲} τ + (1−α) ∫_b^1 τ] = μ̲`.

**Formalization Note.** The denominator is required to be nonzero (the quotient is otherwise
undefined). -/
def eq8 (V dens : ℝ → ℝ) (α lo hi : ℝ) : Prop :=
  (α * ∫ x in (0 : ℝ)..lo, dens x + (1 - α) * ∫ x in (cutoffB V lo hi)..1, dens x) ≠ 0 ∧
    (α * ∫ x in (0 : ℝ)..lo, x * dens x + (1 - α) * ∫ x in (cutoffB V lo hi)..1, x * dens x) /
      (α * ∫ x in (0 : ℝ)..lo, dens x + (1 - α) * ∫ x in (cutoffB V lo hi)..1, dens x) = lo

/-- Equation (9) (arXiv:2602.09490v3, p. 26 (PDF 27)):
`[α ∫_{μ̄}^1 μτ + (1−α) ∫_0^b μτ] / [α ∫_{μ̄}^1 τ + (1−α) ∫_0^b τ] = μ̄`, denominator nonzero. -/
def eq9 (V dens : ℝ → ℝ) (α lo hi : ℝ) : Prop :=
  (α * ∫ x in hi..1, dens x + (1 - α) * ∫ x in (0 : ℝ)..(cutoffB V lo hi), dens x) ≠ 0 ∧
    (α * ∫ x in hi..1, x * dens x + (1 - α) * ∫ x in (0 : ℝ)..(cutoffB V lo hi), x * dens x) /
      (α * ∫ x in hi..1, dens x + (1 - α) * ∫ x in (0 : ℝ)..(cutoffB V lo hi), dens x) = hi

/-- `Ψ₁(μ̲, μ̄, α) = α ∫_0^{μ̲} (μ − μ̲) τ(μ) dμ + (1 − α) ∫_{b(μ̲,μ̄)}^1 (μ − μ̲) τ(μ) dμ`
(arXiv:2602.09490v3, proof of Proposition 1, p. 62 (PDF 63)). -/
noncomputable def psi1 (V dens : ℝ → ℝ) (α lo hi : ℝ) : ℝ :=
  α * ∫ x in (0 : ℝ)..lo, (x - lo) * dens x +
    (1 - α) * ∫ x in (cutoffB V lo hi)..1, (x - lo) * dens x

/-- `Ψ₂(μ̲, μ̄, α) = α ∫_{μ̄}^1 (μ − μ̄) τ(μ) dμ + (1 − α) ∫_0^{b(μ̲,μ̄)} (μ − μ̄) τ(μ) dμ`
(arXiv:2602.09490v3, proof of Proposition 1, p. 62 (PDF 63)). -/
noncomputable def psi2 (V dens : ℝ → ℝ) (α lo hi : ℝ) : ℝ :=
  α * ∫ x in hi..1, (x - hi) * dens x +
    (1 - α) * ∫ x in (0 : ℝ)..(cutoffB V lo hi), (x - hi) * dens x

/-- The rectangle `D = {(μ̲, μ̄) : μ̲ ∈ [0, μ₀], μ̄ ∈ [μ₀, 1]}` (arXiv:2602.09490v3, proof of
Proposition 1, p. 63 (PDF 64)). -/
def rectD (x₀ : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 x₀ ∧ p.2 ∈ Icc x₀ 1}

/-- `[μ̲, μ̄]` is the optimal trust region at alignment `α` (the trust region of Proposition 1,
arXiv:2602.09490v3, p. 26 (PDF 27)): some optimal strategy is a TRS with trust region
`[μ̲, μ̄]`, and every optimal strategy is equivalent to a TRS with this trust region. -/
def IsOptimalTrustInterval (D : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2)))
    (α lo hi : ℝ) : Prop :=
  lo ≤ hi ∧
    (∃ (σ : AgentStrat D) (P : Belief (Fin 2) → Belief (Fin 2)),
      IsOptimal D τ α σ ∧ IsTRS D σ (trustInterval lo hi) P) ∧
    ∀ σ : AgentStrat D, IsOptimal D τ α σ →
      ∃ (σ' : AgentStrat D) (P : Belief (Fin 2) → Belief (Fin 2)),
        IsTRS D σ' (trustInterval lo hi) P ∧ Equivalent D τ α σ σ'

/-- Information sensitivity (arXiv:2602.09490v3, Definition 4, p. 27 (PDF 28)): `U₁` is less
information-sensitive at higher beliefs than `U₂` if `U₁''(μ)/U₂''(μ)` is decreasing in `μ`;
here `V₁ = U₁''`, `V₂ = U₂''`.

**Formalization Note.** "Decreasing" is read weakly, and the ratio condition is written in the
cross-multiplied (likelihood-ratio) form `V₁(y) V₂(x) ≤ V₁(x) V₂(y)` for `0 ≤ x ≤ y ≤ 1`. Where
`V₂ > 0` (in Section 4, on `(0, 1)`) this is exactly "`V₁/V₂` weakly decreasing"; the form stays
meaningful where `V₂` vanishes. -/
def IsLessInfoSensitive (V₁ V₂ : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → V₁ y * V₂ x ≤ V₁ x * V₂ y

end RobustTrust


