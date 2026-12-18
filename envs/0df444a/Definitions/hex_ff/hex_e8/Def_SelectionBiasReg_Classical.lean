-- Prove2me | Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
-- name    : SelectionBiasReg_Classical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:53.749485+00:00
-- url     : https://prove2.me/theorems/ffe80b95-a39e-575e-aac8-294cd71f0c3e
-- title:
--   Linear regressors, Heckman model and classes, outcome censoring and bounded-friction selectors
-- statement:
--   $F_{lin}=\{x\mapsto w^\top x\}$ on $\mathbb R^d$; $\Phi$ the standard normal CDF; the Heckman selectors $\Phi((v^\top x/\sigma'+\rho(y-w^\top x)/\sigma)/\sqrt{1-\rho^2})$ with $\rho\in(-1,1)$, $\sigma,\sigma'>0$; the Gaussian noise class $\{N(0,\sigma^2):\sigma>0\}$; Heckman's noise $(\xi,\xi')$ jointly normal with correlation $\rho$ and independent of $X$; the outcome-censoring selectors $1\{y\in S\}$ with $\nu(S)>0$; the bounded-friction selectors $G(\rho(x)y-h(x,y))$ with $\rho\in[\rho_L,\rho_U]$ and $|h|\le C$; and covariate classes that separate distinct linear functions.
--
--   **Formalization Note.** The jointly normal pair is written $\xi=\sigma Z_1$, $\xi'=\sigma'(\rho Z_1+\sqrt{1-\rho^2}Z_2)$. Bounded-friction selectors have measurable $\rho,h$, as Definition 4 requires.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Equation (2), p. 11; Definition 1, p. 7; pp. 26–27, 31; Example 5.11, p. 34

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # Classical concept classes: linear regressors, Heckman, outcome censoring, bounded friction

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1: equation (2) (p. 11), Definition 1
(p. 7), Proposition 5.2 and the Heckman classes (pp. 26–27), the outcome-censoring classes
(p. 31), Example 5.11 (p. 34). -/

/-- The covariate space `ℝ^d` (Euclidean). -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The linear class `F_lin = {x ↦ w⊤x : w ∈ ℝ^d}` of equation (2), p. 11. -/
def linF (d : ℕ) : Set (Rd d → ℝ) :=
  {f | ∃ w : Rd d, ∀ x, f x = inner ℝ w x}

/-- The standard normal distribution function `Φ`. -/
noncomputable def Phi (t : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) t

/-- The `N(0, σ²)` density `φ_σ`. -/
noncomputable def gaussDensity (σ : ℝ) : ℝ → ℝ :=
  gaussianPDFReal 0 (Real.toNNReal (σ ^ 2))

/-- Heckman's selection function (Proposition 5.2, p. 26):
`(x, y) ↦ Φ((v⊤x/σ′ + ρ(y − w⊤x)/σ) / √(1 − ρ²))`. -/
noncomputable def heckmanSelector {d : ℕ} (v w : Rd d) (ρ σ σ' : ℝ) : Rd d → ℝ → ℝ :=
  fun x y => Phi ((inner ℝ v x / σ' + ρ * (y - inner ℝ w x) / σ) / Real.sqrt (1 - ρ ^ 2))

/-- The Heckman selector class `S` of p. 27: `v, w ∈ ℝ^d`, `ρ ∈ (−1, 1)`, `σ, σ′ > 0`. -/
def heckmanS (d : ℕ) : Set (Rd d → ℝ → ℝ) :=
  {s | ∃ (v w : Rd d) (ρ σ σ' : ℝ), ρ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < σ ∧ 0 < σ' ∧
    s = heckmanSelector v w ρ σ σ'}

/-- The Gaussian noise class `Q = {N(0, σ²) : σ > 0}` (pp. 27, 31), by densities. -/
def gaussianQ : Set (ℝ → ℝ) :=
  {q | ∃ σ : ℝ, 0 < σ ∧ q = gaussDensity σ}

/-- **Definition 1 (Heckman's model)**, p. 7, the noise part: `(ξ, ξ′)` jointly normal with
`ξ ∼ N(0, σ²)`, `ξ′ ∼ N(0, σ′²)`, `Corr(ξ, ξ′) = ρ`, independent of the covariate `X`.

**Formalization Note.** Written through the standard representation
`ξ = σ Z₁`, `ξ′ = σ′(ρ Z₁ + √(1 − ρ²) Z₂)` with `Z₁, Z₂` independent standard normals independent of
`X`; every jointly normal pair with these moments has this joint law with `X`, and all statements
using the model depend only on that joint law. This predicate records the hypotheses on
`(X, Z₁, Z₂)`. -/
structure HeckmanNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → Rd d) (Z₁ Z₂ : Ω → ℝ) : Prop where
  measurable_X : Measurable X
  measurable_Z₁ : Measurable Z₁
  measurable_Z₂ : Measurable Z₂
  indep_X : IndepFun X (fun ω => (Z₁ ω, Z₂ ω)) P
  indep_Z : IndepFun Z₁ Z₂ P
  law_Z₁ : P.map Z₁ = gaussianReal 0 1
  law_Z₂ : P.map Z₂ = gaussianReal 0 1

/-- The outcome-censoring selector class `S_out = {(x, y) ↦ 1{y ∈ S} : S ⊆ ℝ measurable,
ν(S) > 0}` (p. 31). -/
def outcomeS (d : ℕ) : Set (Rd d → ℝ → ℝ) :=
  {s | ∃ S : Set ℝ, MeasurableSet S ∧ 0 < volume S ∧ s = fun _ y => S.indicator 1 y}

/-- **Example 5.11 (Bounded-friction participation costs)**, p. 34: the selector class
`S_BF = {s_{ρ,h}(x, y) = G(ρ(x) y − h(x, y)) : ρ : X → [ρ_L, ρ_U], h : X × ℝ → [−C, C]}` on
`X = ℝ^d`.

**Formalization Note.** Definition 4 requires selection functions to be jointly measurable; the
class keeps the members with `ρ` and `h` measurable (`G` is monotone, hence measurable), which
is the measurable part of the printed class (encoding of the standing assumption). -/
def boundedFrictionS (d : ℕ) (ρL ρU C : ℝ) (G : ℝ → ℝ) : Set (Rd d → ℝ → ℝ) :=
  {s | ∃ (ρ : Rd d → ℝ) (h : Rd d → ℝ → ℝ), Measurable ρ ∧ Measurable (Function.uncurry h) ∧
    (∀ x, ρ x ∈ Set.Icc ρL ρU) ∧ (∀ x y, h x y ∈ Set.Icc (-C) C) ∧
    s = fun x y => G (ρ x * y - h x y)}

/-- The covariate classes of Example 5.11 (p. 34): every member separates distinct linear
functions, `D⋆({x : f(x) ≠ f′(x)}) > 0` whenever `f ≠ f′` in `F_lin`. -/
def SeparatesLinear {d : ℕ} (D : Set (Measure (Rd d))) : Prop :=
  ∀ μ ∈ D, ∀ f ∈ linF d, ∀ f' ∈ linF d, f ≠ f' → 0 < μ {x | f x ≠ f' x}

end SelectionBiasReg


