-- Prove2me | Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
-- name    : ProphetLDP_Wvec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:03.149066+00:00
-- url     : https://prove2.me/theorems/e1efbd21-649a-5a39-a01a-5480166d796d
-- title:
--   The optimal ε-LDP online stopping value W_ε(X) (eq. (7)), with per-user privacy levels
-- statement:
--   Fix mechanisms $Q_1,\dots,Q_n$. A run draws independent pairs $(X_i,Z_i)$ with $X_i\sim F_i$ and $Z_i\mid X_i=x\sim Q_i(\cdot\mid x)$ (`runLaw`). The decision maker sees only the reports: a stopping rule must be adapted to $\mathcal O_i=\sigma(Z_{1:i})$, and earns $X_\tau$ (`stopValue` $=\mathbb E[X_\tau]$). Then (eq. (7))
--   $$\mathcal W_\varepsilon(X)=\sup_{Q_{1:n}\in\mathcal Q_\varepsilon^n}\ \sup_{\tau\in\mathcal T(Q_{1:n})}\mathbb E[X_\tau].$$
--   `Wvec εs F` is the same value when user $i$ must use an $\varepsilon_i$-LDP mechanism (Corollary 5.5), and `W ε F = Wvec (fun _ => ε) F`.
--
--   **Formalization Note.** One output space $\Omega$ (any measurable space in `Type`) serves all users; a family $\Omega_i$ embeds in its disjoint union, so nothing is lost. The paper's $\max$ is a supremum here; that it is attained is part of Theorem 4.4. Values in $[0,\infty]$.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, §3.3, eq. (7), pp. 7–8; Corollary 5.5, p. 13

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_a7.hex_02.Def_ProphetLDP_IsStoppingRule

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# The optimal `ε`-LDP online stopping value `W_ε(X)`

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, §3.3, eq. (7), pp. 7–8 (PDF 8–9); per-user levels, Corollary 5.5, p. 13 (PDF 14).

"given `Q_{1:n} ∈ Q_ε^n`, for any `x ∈ X` and any `i ∈ [n]`, `(Z_i | X_i = x) ∼ Q_i(· | x)`. Given that the `X_i` are
independent, so are the `Z_i`. The observable information therefore corresponds to the filtration
`O = (O_i)` where `O_i = σ(Z_{1:i})`. We denote `T(Q_{1:n})` the set of stopping rules adapted to `O`. …
`W_ε(X) := max_{Q_{1:n}∈Q_ε^n} max_{τ∈T(Q_{1:n})} E[X_τ]` (7)." Corollary 5.5: "possibly distinct privacy levels
`ε = (ε_1, …, ε_n) ≥ 0`".

**Formalization Note.**
* A run of mechanisms `Q : Fin n → Kernel ℝ≥0 Ω` on laws `F` is the product law
  `runLaw F Q = ⊗_i (F i ⊗ Q i)` of the pairs `(X_i, Z_i)` on `Fin n → ℝ≥0 × Ω`: the `X_i` are
  independent with laws `F i`, and `Z_i | X_i = x ∼ Q_i(· | x)` independently across users.
* The stopping rule sees only the reports: it is adapted to `σ(Z_{1:i})` (`IsStoppingRule` on the
  observations `ω ↦ (ω i).2`); its reward is `X_τ` with `X_∞ = 0`.
* One output space `Ω : Type` serves every user. This loses nothing: a family of spaces `Ω_i` embeds
  in its disjoint union, preserving privacy and the information each report carries. Output spaces
  range over all measurable spaces in `Type`.
* `Wvec εs F` allows a privacy level `εs i` per user (Corollary 5.5); `W ε F = Wvec (fun _ => ε) F`
  is eq. (7). The paper's `max` is a supremum here; attainment is part of Theorem 4.4.
-/

/-- The law of the run `((X_i, Z_i))_i`: independent pairs with `X_i ∼ F i`, `Z_i | X_i ∼ Q i`. -/
noncomputable def runLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (F : Fin n → Measure ℝ≥0)
    (Q : Fin n → Kernel ℝ≥0 Ω) : Measure (Fin n → ℝ≥0 × Ω) :=
  Measure.pi fun i => F i ⊗ₘ Q i

/-- `E[X_τ]` for the mechanisms `Q` and a stopping rule `τ` of the run. -/
noncomputable def stopValue {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (F : Fin n → Measure ℝ≥0)
    (Q : Fin n → Kernel ℝ≥0 Ω) (τ : (Fin n → ℝ≥0 × Ω) → WithTop (Fin n)) : ℝ≥0∞ :=
  ∫⁻ ω, stopped (fun i ω => (ω i).1) τ ω ∂(runLaw F Q)

/-- The optimal LDP online stopping value with per-user privacy levels `εs`: the supremum of
`E[X_τ]` over `εs i`-LDP mechanisms `Q_i` and stopping rules adapted to `σ(Z_{1:i})`. -/
noncomputable def Wvec {n : ℕ} (εs : Fin n → ℝ) (F : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Fin n → Kernel ℝ≥0 Ω) (_ : ∀ i, IsLDP (εs i) (Q i))
    (τ : (Fin n → ℝ≥0 × Ω) → WithTop (Fin n))
    (_ : IsStoppingRule (fun i (ω : Fin n → ℝ≥0 × Ω) => (ω i).2) τ),
    stopValue F Q τ

/-- `W_ε(X)` (eq. (7)): the optimal `ε`-LDP online stopping value. -/
noncomputable def W {n : ℕ} (ε : ℝ) (F : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  Wvec (fun _ => ε) F

end ProphetLDP


