-- Prove2me | Definitions.hex_1e.hex_46.Def_SelectionBiasReg_AhnPowell
-- name    : SelectionBiasReg_AhnPowell
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:40.185296+00:00
-- url     : https://prove2.me/theorems/1e46f06f-3646-5884-a45c-597a3e9d7db7
-- title:
--   The Ahn–Powell class $\Theta_{AP}$ and the matrix $\Gamma_\theta$ of Theorem 5.4
-- statement:
--   $\Theta_{AP}$ consists of the tuples with $f(x)=w^\top x$, a noise density with finite first moment, and a correction function $\lambda_\theta$ with $m_\theta(x)=f(x)+\lambda_\theta(p_\theta(x))$ for $D$-a.e. $x$ with $p_\theta(x)>0$. For an instrument map $z$, $x_\theta(t)=E_\theta[X\mid p_\theta(X)=t,D=1]$ and $z_\theta(t)=E_\theta[z(X)\mid p_\theta(X)=t,D=1]$ are conditional expectations in the selected population $p_\theta(x)D(dx)$, and $\Gamma_\theta=E_\theta[p_\theta(X)^2(z(X)-z_\theta(p_\theta(X)))(X-x_\theta(p_\theta(X)))^\top]$. $\Theta_{AP}^\Gamma$ is the set of tuples of $\Theta_{AP}$ whose $\Gamma_\theta$ is well-defined and nonsingular.
--
--   **Formalization Note.** $\lambda_\theta$ is Borel measurable; the paper's unspecified "smooth" is a special case. "Well-defined" requires integrability of every entry.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Definition 3, p. 8; Section 5.2.2 and Theorem 5.4, p. 29

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # The Ahn–Powell joint class `Θ_AP` and the matrix `Γ_θ`

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Definition 3 (p. 8), Section 5.2.2 and
Theorem 5.4 (p. 29). -/

variable {d : ℕ}

/-- The Ahn–Powell joint class `Θ_AP` (p. 29): tuples `(f, s, D, Q)` of Definition 4 on `ℝ^d` with
`f(x) = w⊤x`, `Q` a density with finite first moment, and, for some correction function `λ_θ`,
`m_θ(x) = f(x) + λ_θ(p_θ(x))` for `D`-a.e. `x` with `p_θ(x) > 0`.

**Formalization Note.** The paper asks for "some smooth function `λ_θ`" without saying which
smoothness; its proof of Theorem 5.4 uses no property of `λ_θ`. The class takes `λ_θ` Borel
measurable, which contains every smoothness reading (a generalization, disclosed with
Theorem 5.4). -/
def thetaAP (d : ℕ) : Set (Tuple (Rd d)) :=
  {θ | θ.WellFormed ∧ θ.f ∈ linF d ∧ Integrable (fun t => t * θ.q t) ∧
    ∃ lam : ℝ → ℝ, Measurable lam ∧
      ∀ᵐ x ∂θ.D, 0 < propensity θ x → selectedMean θ x = θ.f x + lam (propensity θ x)}

/-- The selected population `Pr_θ(X ∈ dx, D = 1) = p_θ(x) D(dx)` (p. 30). -/
noncomputable def selectedLaw (θ : Tuple (Rd d)) : Measure (Rd d) :=
  θ.D.withDensity (fun x => ENNReal.ofReal (propensity θ x))

/-- `x_θ(p_θ(x))`, where `x_θ(t) := E_θ[X | p_θ(X) = t, D = 1]` (Theorem 5.4): the conditional
expectation of `X` given `σ(p_θ(X))` in the selected population, as a function of `x`. -/
noncomputable def apCondMeanX (θ : Tuple (Rd d)) : Rd d → Rd d :=
  MeasureTheory.condExp (MeasurableSpace.comap (propensity θ) inferInstance) (selectedLaw θ) id

/-- `z_θ(p_θ(x))`, where `z_θ(t) := E_θ[z(X) | p_θ(X) = t, D = 1]` (Theorem 5.4). -/
noncomputable def apCondMeanZ (θ : Tuple (Rd d)) (z : Rd d → Rd d) : Rd d → Rd d :=
  MeasureTheory.condExp (MeasurableSpace.comap (propensity θ) inferInstance) (selectedLaw θ) z

/-- The integrand of entry `(i, j)` of
`Γ_θ := E_θ[p_θ(X)² (z(X) − z_θ(p_θ(X))) (X − x_θ(p_θ(X)))⊤]` (Theorem 5.4, p. 29). -/
noncomputable def apGammaIntegrand (θ : Tuple (Rd d)) (z : Rd d → Rd d) (i j : Fin d)
    (x : Rd d) : ℝ :=
  propensity θ x ^ 2 * (z x i - apCondMeanZ θ z x i) * (x j - apCondMeanX θ x j)

/-- The matrix `Γ_θ` of Theorem 5.4, `X ∼ D`. -/
noncomputable def apGamma (θ : Tuple (Rd d)) (z : Rd d → Rd d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ x, apGammaIntegrand θ z i j x ∂θ.D

/-- "`Γ_θ` is well-defined" (Theorem 5.4): the conditional means `x_θ`, `z_θ` exist (`X` and
`z(X)` integrable in the selected population) and every entry of the integrand is integrable.

**Formalization Note.** Stated explicitly so that no Bochner integral is read as `0` for a
non-integrable integrand. -/
def APGammaWellDefined (θ : Tuple (Rd d)) (z : Rd d → Rd d) : Prop :=
  Integrable id (selectedLaw θ) ∧ Integrable z (selectedLaw θ) ∧
    ∀ i j, Integrable (apGammaIntegrand θ z i j) θ.D

/-- The tuples of `Θ_AP` whose `Γ_θ` is well-defined and nonsingular (Theorem 5.4's hypothesis,
read per tuple).

**Formalization Note.** Theorem 5.4 prints "for each θ ∈ Θ_AP … suppose that Γ_θ is well-defined
and nonsingular. Then Θ_AP satisfies Condition 1". Read literally this is a hypothesis on the whole
class that never holds (a point-mass covariate law gives `Γ_θ = 0`), and the theorem would be
vacuous; the per-tuple reading is the class below. -/
def thetaAPGamma (d : ℕ) (z : Rd d → Rd d) : Set (Tuple (Rd d)) :=
  {θ | θ ∈ thetaAP d ∧ APGammaWellDefined θ z ∧ (apGamma θ z).det ≠ 0}

end SelectionBiasReg


