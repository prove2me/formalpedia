-- Prove2me | Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage
-- name    : MoriSovereignty_Savage
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:47.287019+00:00
-- url     : https://prove2.me/theorems/6711320d-9fa0-5cef-8b46-c7364403dfbd
-- title:
--   Savage setting: SEU-rationality, nonatomic beliefs, Definitions 6–8, lottery acts, ranges $Z$, $\hat Z$
-- statement:
--   $(S, \Sigma)$ is a measurable space of states; each $X_i$ carries a σ-algebra and $X$, $X_{-i}$ the product σ-algebras; acts are measurable $f : S \to X$. $\succsim$ is **SEU-rational** if there are a nonconstant, bounded, measurable $u : X \to \mathbb R$ and a countably additive, nonatomic probability $\pi$ on $\Sigma$ such that $\int_S u(f(s))\,d\pi(s)$ represents $\succsim$. $P^{f,i} = \pi_i \circ f^{-1}$.
--
--   **Definition 6.** $\succsim_i$ satisfies mutual independence if $f \sim_i g$ whenever $P^{f,i}_i = P^{g,i}_i$ and $P^{f,i}_{-i} = P^{g,i}_{-i}$.
--   $\Lambda = \{E \in \Sigma : \pi_i(E) = \pi_j(E)\ \forall i, j\}$; $f$ is a **lottery** ($f \in \hat F$) if $f^{-1}(Y) \in \Lambda$ for every measurable $Y \subseteq X$.
--   **Definition 7.** Restricted sovereignty: for lotteries $f, g$ with $P^f_{-i} = P^g_{-i}$, $f \succsim_0 g \iff f \succsim_i g$.
--   **Definition 8.** Minimal self-interest: some $i$, $x_i, y_i, x_{-i}$ with $(x_i, x_{-i}) \succ_i (y_i, x_{-i})$ as constant acts.
--   $Z = \{(\pi_i(E))_{i} : E \in \Sigma\}$, $\hat Z = \{(\pi_0(E), (\pi_i(E))_i) : E \in \Sigma\}$.
--
--   **Formalization Note** Nonatomic means every measurable set of positive measure has a measurable subset of strictly smaller positive measure (stronger than Mathlib's `NoAtoms`).
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, §5, pp. 18–20; Appendix A.7, p. 33

import Mathlib
import Definitions.hex_d9.hex_29.Def_MoriSovereignty_Outcomes

namespace MoriSovereignty

open MeasureTheory

variable {S : Type*} [MeasurableSpace S] {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- A measure is **nonatomic**: every measurable set of positive measure has a measurable subset of
strictly smaller positive measure (arXiv:2606.25904v2, §5, p. 18).

**Formalization Note** This is the measure-theoretic notion used by Lyapunov's theorem and by
Dubins–Spanier (pp. 33–34). It is stronger than Mathlib's `NoAtoms` (null singletons), which does
not exclude atoms in general measurable spaces. -/
def IsNonatomic (μ : Measure S) : Prop :=
  ∀ A : Set S, MeasurableSet A → 0 < μ A → ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B < μ A

/-- A **preference over acts** `≿ ⊆ F × F`, where acts are maps `S → X`
(arXiv:2606.25904v2, §5, p. 18). Only Σ-measurable acts are compared by the definitions below. -/
abbrev ActPref (S : Type*) {ι : Type*} (X : ι → Type*) : Type _ :=
  (S → ∀ j, X j) → (S → ∀ j, X j) → Prop

/-- **SEU-rationality** (arXiv:2606.25904v2, §5, p. 18): there are a nonconstant, bounded,
measurable utility index `u : X → ℝ` and a countably additive nonatomic probability measure `π` on
`Σ` such that `∫_S u(f(s)) dπ(s)` represents `≿` on acts.

**Formalization Note** `X = ∏ X_i` carries the product σ-algebra (`MeasurableSpace.pi`). Acts are
the `Measurable` maps `S → X`. Mathlib measures are countably additive. The integrand `u ∘ f` is
bounded and measurable, hence integrable for the probability measure `π`. -/
def IsSEU (r : ActPref S X) (u : (∀ j, X j) → ℝ) (π : Measure S) : Prop :=
  IsProbabilityMeasure π ∧ IsNonatomic π ∧ Measurable u ∧ (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧
    (∃ x y, u x ≠ u y) ∧
    ∀ f g : S → ∀ j, X j, Measurable f → Measurable g →
      (r f g ↔ ∫ s, u (g s) ∂π ≤ ∫ s, u (f s) ∂π)

/-- **Definition 6 (mutual independence over acts)** (arXiv:2606.25904v2, Definition 6, p. 18): for
any acts `f, g` whose induced distributions `P^{f,i} = π_i ∘ f⁻¹`, `P^{g,i}` have the same marginal
on `X_i` and the same marginal on `X_{-i}`, `f ∼_i g`. -/
def MutualIndepActs (r : ActPref S X) (π : Measure S) (i : ι) : Prop :=
  ∀ f g : S → ∀ j, X j, Measurable f → Measurable g →
    (π.map f).map (fun x => x i) = (π.map g).map (fun x => x i) →
    (π.map f).map (projOthers i) = (π.map g).map (projOthers i) → r f g ∧ r g f

/-- An event in `Λ` (arXiv:2606.25904v2, §5, p. 19): a measurable `E` on whose probability all
individuals agree, `π_i(E) = π_j(E)` for all `i, j`. -/
def AgreedEvent (π : ι → Measure S) (E : Set S) : Prop :=
  MeasurableSet E ∧ ∀ i j, π i E = π j E

/-- A **lottery** act `f ∈ F̂` (arXiv:2606.25904v2, §5, p. 19): `f` is an act and
`f⁻¹(Y) ∈ Λ` for every measurable `Y ⊆ X`. -/
def IsLotteryAct (π : ι → Measure S) (f : S → ∀ j, X j) : Prop :=
  Measurable f ∧ ∀ A : Set (∀ j, X j), MeasurableSet A → AgreedEvent π (f ⁻¹' A)

/-- **Definition 7 (restricted individual sovereignty)** (arXiv:2606.25904v2, Definition 7, p. 19):
for any `i` and lotteries `f, g ∈ F̂` with `P^f_{-i} = P^g_{-i}`, `f ≿_0 g` iff `f ≿_i g`.

**Formalization Note** For a lottery act all individuals induce the same distribution
`P^f = P^{f,j}`; it is written with individual `i`'s belief. -/
def RestrictedSovereign (r0 : ActPref S X) (r : ι → ActPref S X) (π : ι → Measure S) : Prop :=
  ∀ (i : ι) (f g : S → ∀ j, X j), IsLotteryAct π f → IsLotteryAct π g →
    ((π i).map f).map (projOthers i) = ((π i).map g).map (projOthers i) → (r0 f g ↔ r i f g)

/-- **Definition 8 (minimal self-interest)** (arXiv:2606.25904v2, Definition 8, p. 20): some
individual `i` has `x_i, y_i ∈ X_i`, `x_{-i} ∈ X_{-i}` with `f ≻_i g` for the constant acts
`f ≡ (x_i, x_{-i})`, `g ≡ (y_i, x_{-i})`. -/
def MinimalSelfInterest [DecidableEq ι] (r : ι → ActPref S X) : Prop :=
  ∃ (i : ι) (xi yi : X i) (xo : Others X i),
    r i (fun _ => joinAt i xi xo) (fun _ => joinAt i yi xo) ∧
      ¬ r i (fun _ => joinAt i yi xo) (fun _ => joinAt i xi xo)

/-- The range `Z = {(π_1(E), …, π_n(E)) : E ∈ Σ} ⊆ ℝ^n` of the vector measure `π = (π_i)_{i ∈ I}`
(arXiv:2606.25904v2, Appendix A.7, p. 33). -/
def rangeZ (π : ι → Measure S) : Set (ι → ℝ) :=
  {z | ∃ E : Set S, MeasurableSet E ∧ ∀ i, z i = (π i E).toReal}

/-- The range `Ẑ = {(π_0(E), π_1(E), …, π_n(E)) : E ∈ Σ}` of `π̂ = (π_i)_{i=0}^n`
(arXiv:2606.25904v2, Appendix A.7, p. 33).

**Formalization Note** A point of `ℝ^{n+1}` is a pair `(z_0, z) ∈ ℝ × ℝ^ι`. -/
def rangeZhat (π0 : Measure S) (π : ι → Measure S) : Set (ℝ × (ι → ℝ)) :=
  {p | ∃ E : Set S, MeasurableSet E ∧ p.1 = (π0 E).toReal ∧ ∀ i, p.2 i = (π i E).toReal}

end MoriSovereignty


