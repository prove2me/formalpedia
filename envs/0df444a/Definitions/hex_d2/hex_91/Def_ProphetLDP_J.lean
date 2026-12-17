-- Prove2me | Definitions.hex_d2.hex_91.Def_ProphetLDP_J
-- name    : ProphetLDP_J
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:54.18768+00:00
-- url     : https://prove2.me/theorems/d2917091-c9d8-5808-86fa-e3d6ba096eeb
-- title:
--   Posterior mean E[X | Z], the one-step objective J_w(Q) (eq. (12)) and the LDP dynamic programme 𝒲_i (eq. (10))
-- statement:
--   For one user, $X\sim F$ and $Z\mid X=x\sim Q(\cdot\mid x)$, the pair $(X,Z)$ has law $F\otimes Q$. `posteriorMean F Q` is $\mathbb E[X\mid Z]$ (conditional expectation given $\sigma(Z)$, a function of $Z$). For $w\ge0$,
--   $$J_w(Q)=\mathbb E\big[\max(\mathbb E[X\mid Z],w)\big]\quad\text{(eq. (12))},\qquad \texttt{oneStepSup}\ \varepsilon\ F\ w=\sup_{Q\in\mathcal Q_\varepsilon}J_w(Q)\quad\text{(eq. (11))}.$$
--   The LDP backward dynamic programme (eq. (10)) is $\mathcal W_{n+1}=0$ and $\mathcal W_i=\sup_{Q_i\in\mathcal Q_\varepsilon}\mathbb E[\max(\mathbb E[X_i\mid Z_i],\mathcal W_{i+1})]$; in Lean `calW ε F i` is $\mathcal W_{i+1}$ (0-based), so $\mathcal W_1$ is `calW ε F 0`.
--
--   **Formalization Note.** $J$ is the lower integral of $\max(\mathrm{ofReal}\,\mathbb E[X\mid Z],w)$ in $[0,\infty]$ (the posterior mean is non-negative a.s.); $w\in[0,\infty]$, finite in every theorem. The supremum is over every output space in `Type`.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, §4, eqs. (8)–(12), pp. 8–9; Proposition 4.1, p. 9

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# Posterior means, the one-step objective `J_w(Q)` and the LDP dynamic programme `𝒲_i`

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, §4, eqs. (8)–(12), pp. 8–9 (PDF 9–10); Proposition 4.1, p. 9 (PDF 10).

"`E[X_i | Z_i]`, the posterior mean of `X_i` given `Z_i`, is a sufficient statistic" (p. 8). Proposition 4.1:
"define the sequence `(𝒲_i(X))_{i∈[n]}` as `𝒲_{n+1}(X) = 0` and for `i ∈ [n]`,
`𝒲_i(X) = max_{Q_i∈Q_ε} E[max(E[X_i | Z_i], 𝒲_{i+1}(X))]` (10)." "it is enough to solve for `w ≥ 0`, `X ∼ F` and
`(Z | X = x) ∼ Q(· | x)` the optimization problem `max_{Q∈Q_ε} J_w(Q)` (11), where `J_w(Q) := E[max(E[X | Z], w)]` (12)."

**Formalization Note.**
* For one user with value law `F` and mechanism `Q`, the pair `(X, Z)` has law `F ⊗ Q`
  (`Measure.compProd`). `posteriorMean F Q` is `E[X | Z]`: Mathlib's conditional expectation of
  `(x, z) ↦ x` given `σ(Z)` (the σ-algebra pulled back by `Prod.snd`), a function of `z` alone,
  defined up to a null set. `X` is integrable whenever `F` has a finite mean.
* `J F Q w = E[max(E[X | Z], w)]`, computed as a lower integral in `[0, ∞]` of
  `max(ofReal E[X | Z], w)`; the posterior mean is non-negative almost surely, so this is the paper's
  expectation. `w` ranges over `[0, ∞]`; every theorem uses a finite `w`.
* `oneStepSup ε F w = sup_{Q ∈ Q_ε} J_w(Q)` over every output space `Ω : Type` (eq. (11)); the
  paper's `max` is a supremum here.
* `calW ε F i` is `𝒲_{i+1}(X)` in the paper's 1-based indexing: `calW ε F n = 0` (the paper's
  `𝒲_{n+1} = 0`, and `0` for every `i ≥ n`), and for `i < n`,
  `calW ε F i = oneStepSup ε (F i) (calW ε F (i+1))`. So `𝒲_1(X) = calW ε F 0`.
-/

/-- The posterior mean `E[X | Z]` for `X ∼ F` and `Z | X ∼ Q`, on the pair space `ℝ≥0 × Ω`. -/
noncomputable def posteriorMean {Ω : Type*} [MeasurableSpace Ω] (F : Measure ℝ≥0)
    (Q : Kernel ℝ≥0 Ω) : ℝ≥0 × Ω → ℝ :=
  condExp (MeasurableSpace.comap Prod.snd inferInstance) (F ⊗ₘ Q) (fun p => ((p.1 : ℝ≥0) : ℝ))

/-- The one-step objective `J_w(Q) = E[max(E[X | Z], w)]` (eq. (12)). -/
noncomputable def J {Ω : Type*} [MeasurableSpace Ω] (F : Measure ℝ≥0) (Q : Kernel ℝ≥0 Ω)
    (w : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p, max (ENNReal.ofReal (posteriorMean F Q p)) w ∂(F ⊗ₘ Q)

/-- `sup_{Q ∈ Q_ε} J_w(Q)` (eq. (11)), over mechanisms with any output space. -/
noncomputable def oneStepSup (ε : ℝ) (F : Measure ℝ≥0) (w : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Kernel ℝ≥0 Ω) (_ : IsLDP ε Q), J F Q w

/-- The LDP backward dynamic programme (eq. (10)): `calW ε F i = 𝒲_{i+1}(X)` (0-based `i`), with
`calW ε F i = 0` for `i ≥ n`. -/
noncomputable def calW {n : ℕ} (ε : ℝ) (F : Fin n → Measure ℝ≥0) (i : ℕ) : ℝ≥0∞ :=
  if h : i < n then oneStepSup ε (F ⟨i, h⟩) (calW ε F (i + 1)) else 0
termination_by n - i

end ProphetLDP


