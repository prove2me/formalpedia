-- Prove2me | Definitions.hex_ab.hex_db.Def_PersuasionStopping_TimeRisk
-- name    : PersuasionStopping_TimeRisk
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:58.602625+00:00
-- url     : https://prove2.me/theorems/abdb1ecf-061b-597d-8e43-6d43b14dc7d0
-- title:
--   Regular solutions (Definition 1) and the slope ranges J̄, J̲ of Section 4
-- statement:
--   **Definition 1** (p. 15). With $\bar t=\sup_t\operatorname{supp}(f)$, $f,\Lambda$ are regular if (i) $\mu^*=\lim_{t\to\bar t^-}\hat\mu_t$ exists, (ii) $(\mu^*,\bar t)\in\operatorname{supp}(f)$, and (iii) $(\Lambda(\bar t)-\Lambda(t))/(\bar t-t)$ is bounded as $t\to\bar t^-$.
--
--   **Slope ranges** (p. 15). For the time derivative $W'_t$ of $W\in\{U,V\}$: $\bar J_W(t)=\max_{\mu\in\Delta(\Theta)}W'_t(\mu,t)$ and $\underline J_W(t)=\min_{\mu}W'_t(\mu,t)$, read as supremum and infimum in $\overline{\mathbb R}$; and $\bar J_W^{-1}(y)=\sup\{s\in T:\bar J_W(s)\ge y\}$, the largest point of the inverse correspondence.
--
--   **Formalization Note.** Definition 1 presupposes that $f,\Lambda$ solve (D); that hypothesis is kept separate in Theorem 4. At $y=\underline J_W(\underline t)$ with $\underline t\in T$ the set defining $\bar J_W^{-1}(y)$ contains $\underline t$ and is bounded, so its real supremum is not a default value.
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, §4.2, Definition 1, p. 15

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping

namespace Model

variable {Θ : Type} [Fintype Θ] (M : Model Θ)

/-- Regularity of `f` and `Λ` (Definition 1, p. 15), with `t̄ = sup_t supp(f)`:
(i) `μ* = lim_{t → t̄⁻} μ̂_t` exists, (ii) `(μ*, t̄) ∈ supp(f)`, and
(iii) `(Λ(t̄) − Λ(t))/(t̄ − t)` is bounded as `t → t̄⁻` (with `Λ(t) = Λ([0, t))`).

**Formalization Note.** Definition 1 is stated for `f`, `Λ` solving (D); that hypothesis is kept
separate (`SolvesD`) in the theorems that use regularity. -/
def IsRegular (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) : Prop :=
  ∃ μstar : Θ → ℝ, Tendsto (contBeliefN f) (𝓝[<] (supTime f)) (𝓝 μstar) ∧
    InSupport f (μstar, supTime f) ∧
    ∃ K : ℝ, ∀ᶠ t in 𝓝[<] (supTime f), |(cdf Λ (supTime f) - cdf Λ t) / (supTime f - t)| ≤ K

/-- `J̄_W(t) = max_{μ ∈ Δ(Θ)} W'_t(μ, t)` (p. 15), for the time derivative `W1 = W'_t`, read as a
supremum in `EReal`. -/
noncomputable def Jsup (W1 : (Θ → ℝ) → ℝ → ℝ) (t : ℝ) : EReal :=
  ⨆ μ ∈ stdSimplex ℝ Θ, ((W1 μ t : ℝ) : EReal)

/-- `J̲_W(t) = min_{μ ∈ Δ(Θ)} W'_t(μ, t)` (p. 15), read as an infimum in `EReal`. -/
noncomputable def Jinf (W1 : (Θ → ℝ) → ℝ → ℝ) (t : ℝ) : EReal :=
  ⨅ μ ∈ stdSimplex ℝ Θ, ((W1 μ t : ℝ) : EReal)

/-- The inverse `J̄_W⁻¹(y)` of Theorem 4 (p. 15-16), "the max taken over the image of the
correspondence", read as `sup{s ∈ T : J̄_W(s) ≥ y}`. When `J̄_W` is strictly decreasing and `y` is in
its range this is the unique preimage of `y`.

**Formalization Note.** Theorem 4 applies it at `y = J̲_W(t̲)` with `t̲ ∈ T`; there the set contains
`t̲` (as `J̄_W ≥ J̲_W`) and is bounded by `Tbar`, so the real `sSup` is not a default value. -/
noncomputable def JsupInv (W1 : (Θ → ℝ) → ℝ → ℝ) (y : EReal) : ℝ :=
  sSup {s ∈ M.T | y ≤ Jsup W1 s}

end Model

end PersuasionStopping


