-- Prove2me | Definitions.hex_0f.hex_2e.Def_InterferenceDecision_AAGeneral
-- name    : InterferenceDecision_AAGeneral
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:07.147483+00:00
-- url     : https://prove2.me/theorems/0f2e6568-e4b3-5026-9925-37387ea69ddf
-- title:
--   General A/A experiments (Section 4.1): conditional expectations, conditional laws, permuted observations, exchangeability
-- statement:
--   **A/A experiment** (§4.1, pp. 18-21). $Y=(Y_1,\dots,Y_N)\sim Q$, an arbitrary probability law on $\mathbb R^N$ with bounded observations ($\exists M$, $|Y_i|\le M$ a.s.), and $Z_1,\dots,Z_N$ i.i.d. Bernoulli($a$) independent of $Y$ (null hypothesis (18)). For an event $A$ of $Z$:
--   $$E[F(Z,Y)\mid Z\in A]=\frac{\sum_{\zeta\in A}P(Z=\zeta)\int F(\zeta,y)\,dQ(y)}{P(Z\in A)},\qquad Var(F\mid Z\in A)=E[(F-E[F\mid Z\in A])^2\mid Z\in A],$$
--   and the conditional joint law of $G(Z,Y)\in\mathbb R^2$ is $P(Z\in A)^{-1}\sum_{\zeta\in A}P(Z=\zeta)\,\mathrm{law}_Q(G(\zeta,Y))$.
--
--   **Permuted observations** (p. 20). $\tilde Y_i=Y_{\sigma(i)}$ for a uniformly random permutation $\sigma$ independent of $(Y,Z)$; the conditional law of $G(Z,\tilde Y)$ averages $\mathrm{law}_Q(G(\zeta,Y\circ\sigma))$ over the $N!$ permutations.
--
--   **Exchangeability** (Assumption 4.1). The law of $(Y_{\sigma(1)},\dots,Y_{\sigma(N)})$ is $Q$ for every permutation $\sigma$. $V=Var(Y_i)$, $C=Cov(Y_i,Y_j)$ ($i\ne j$).
--
--   The events $\{N_1>0,N_0>0\}$ and $\{N_1>1,N_0>1\}$ are `BothArms` and `BothArms2`.
--
--   **Formalization Note.** Independence of $Y$ and $Z$ is encoded by the product law $Q\otimes\mathrm{Bernoulli}(a)^{\otimes N}$, so conditioning on $Z=\zeta$ is integration against $Q$. The maps $y\mapsto(\widehat{GTE}_N,\widehat{Var}_N)(\zeta,y)$ are measurable, so the push-forwards are genuine laws.
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, §4.1, Assumption 4.1, pp. 18-21

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-!
# General A/A experiments (arXiv:2410.06580v4, Section 4.1, pp. 18-21)

`N` observations `Y = (Y₁, …, Y_N)` with an arbitrary bounded joint law `Q`; assignments
`Z₁, …, Z_N` i.i.d. Bernoulli(`a`), independent of `Y` (the null `H̃₀` of (18)). Under (18) the joint
law of `(Y, Z)` is `Q ⊗ Bernoulli(a)^{⊗N}`, so conditioning on an event of `Z` is a weighted average of
`Q`-integrals over the assignments in the event.
-/

namespace InterferenceDecision

variable {N : ℕ}

/-- The observations are bounded under `Q` (Section 4.1, p. 19): there is `M` with
`sup_i |Y_i| ≤ M` almost surely. -/
def BoundedObs (Q : Measure (Fin N → ℝ)) : Prop :=
  ∃ M : ℝ, ∀ᵐ y ∂Q, ∀ i, |y i| ≤ M

open Classical in
/-- The probability `P(Z ∈ A)` of an event `A` of the assignment vector, `Z_i` i.i.d.
Bernoulli(`a`). -/
noncomputable def assignProb (a : ℝ) (A : (Fin N → Bool) → Prop) : ℝ :=
  ∑ ζ, if A ζ then bernWeight a ζ else 0

open Classical in
/-- In an A/A experiment (Y ∼ Q independent of Z, `Z_i` i.i.d. Bernoulli(`a`)), the conditional
expectation `E[F(Z, Y) | Z ∈ A] = ∑_{ζ ∈ A} P(Z = ζ) ∫ F(ζ, y) dQ(y) / P(Z ∈ A)`. -/
noncomputable def aaCondExp (Q : Measure (Fin N → ℝ)) (a : ℝ) (A : (Fin N → Bool) → Prop)
    (F : (Fin N → Bool) → (Fin N → ℝ) → ℝ) : ℝ :=
  (∑ ζ, if A ζ then bernWeight a ζ * ∫ y, F ζ y ∂Q else 0) / assignProb a A

/-- The conditional variance `Var(F(Z, Y) | Z ∈ A) = E[(F − E[F | Z ∈ A])² | Z ∈ A]` in an A/A
experiment. -/
noncomputable def aaCondVar (Q : Measure (Fin N → ℝ)) (a : ℝ) (A : (Fin N → Bool) → Prop)
    (F : (Fin N → Bool) → (Fin N → ℝ) → ℝ) : ℝ :=
  aaCondExp Q a A (fun ζ y => (F ζ y - aaCondExp Q a A F) ^ 2)

open Classical in
/-- The conditional joint law of `G(Z, Y) ∈ ℝ × ℝ` given `Z ∈ A` in an A/A experiment:
`P(Z ∈ A)⁻¹ ∑_{ζ ∈ A} P(Z = ζ) · (law of G(ζ, Y) under Q)`. -/
noncomputable def aaCondLaw (Q : Measure (Fin N → ℝ)) (a : ℝ) (A : (Fin N → Bool) → Prop)
    (G : (Fin N → Bool) → (Fin N → ℝ) → ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (assignProb a A))⁻¹ •
    ∑ ζ, if A ζ then ENNReal.ofReal (bernWeight a ζ) • Q.map (G ζ) else 0

open Classical in
/-- The conditional joint law given `Z ∈ A` of `G(Z, Ỹ)`, where `Ỹ_i = Y_{σ(i)}` for a uniformly
random permutation `σ` of `{1, …, N}` independent of `(Y, Z)` (Section 4.1, Step 1, p. 20):
`P(Z ∈ A)⁻¹ ∑_{ζ ∈ A} P(Z = ζ) · (1/N!) ∑_σ (law of G(ζ, Y ∘ σ) under Q)`. -/
noncomputable def aaCondLawPerm (Q : Measure (Fin N → ℝ)) (a : ℝ) (A : (Fin N → Bool) → Prop)
    (G : (Fin N → Bool) → (Fin N → ℝ) → ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (assignProb a A))⁻¹ •
    ∑ ζ, if A ζ then ENNReal.ofReal (bernWeight a ζ) •
      (((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞))⁻¹ •
        ∑ σ : Equiv.Perm (Fin N), Q.map (fun y => G ζ (fun i => y (σ i))))
    else 0

/-- Assumption 4.1 (p. 21): the observations are exchangeable under `Q`, i.e. the law of
`(Y_{σ(1)}, …, Y_{σ(N)})` is `Q` for every permutation `σ`. -/
def Exchangeable (Q : Measure (Fin N → ℝ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), Q.map (fun y => fun i => y (σ i)) = Q

/-- `µ = E[Y_i]` under `Q`. -/
noncomputable def obsMean (Q : Measure (Fin N → ℝ)) (i : Fin N) : ℝ := ∫ y, y i ∂Q

/-- `V = Var(Y_i)` under `Q`. -/
noncomputable def obsVar (Q : Measure (Fin N → ℝ)) (i : Fin N) : ℝ :=
  ∫ y, (y i - obsMean Q i) ^ 2 ∂Q

/-- `C = Cov(Y_i, Y_j)` under `Q`. -/
noncomputable def obsCov (Q : Measure (Fin N → ℝ)) (i j : Fin N) : ℝ :=
  ∫ y, (y i - obsMean Q i) * (y j - obsMean Q j) ∂Q

/-- The event `{N₁ > 0, N₀ > 0}` of the assignment vector. -/
def BothArms (ζ : Fin N → Bool) : Prop := 0 < nTreat ζ ∧ 0 < nCtrl ζ

/-- The event `{N₁ > 1, N₀ > 1}` of the assignment vector. -/
def BothArms2 (ζ : Fin N → Bool) : Prop := 1 < nTreat ζ ∧ 1 < nCtrl ζ

end InterferenceDecision


