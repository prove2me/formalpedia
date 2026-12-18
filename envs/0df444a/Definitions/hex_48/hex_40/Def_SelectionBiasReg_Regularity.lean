-- Prove2me | Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
-- name    : SelectionBiasReg_Regularity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:44.35076+00:00
-- url     : https://prove2.me/theorems/48405cfd-0960-5a74-9225-a9e0e179c6fb
-- title:
--   Assumption 1 (regularity), covering numbers (Definition 12) and the product $M(\gamma)$ of Theorem 4.3
-- statement:
--   $P$ is $\sigma$-smooth w.r.t. $\mu_0$ if $P\le\mu_0/\sigma$; a density $q$ is $L$-Lipschitz under translations if $\|q(\cdot-z)-q(\cdot-z')\|_1\le L|z-z'|$. $P_{f,D,Q}$ is the law of $(X,f(X)+\xi)$. **Assumption 1**: each $D\in D$ is $\sigma$-smooth w.r.t. $\mu_X$, each $Q\in Q$ is $\sigma$-smooth w.r.t. $\mu_Y$ and $L$-Lipschitz under translations, and each $P_{f,D,Q}$ is $\sigma^2$-smooth w.r.t. $\mu$. The covering number $N(H,d,\gamma)$ is the least size of a finite $\gamma$-cover. $M(\gamma)=N_{\gamma,L^1(\mu_X)}(F)\,N_{\gamma,L^1(\mu)}(S)\,N_{\gamma,TV}(D)\,N_{\gamma,TV}(Q)$. The module also defines the selection rate $E[s(X,Y)]$ and the constant $C=\max\{3072,1536L/\sigma,768/\sigma^2\}$ from the proof of Theorem 4.3.
--
--   **Formalization Note.** Covering numbers take values in $\mathbb N\cup\{\infty\}$ ($\infty$ when no finite cover exists) and allow arbitrary cover elements. Smoothness is stated as an inequality of measures, which is the pointwise density bound on the support.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Assumption 1, p. 20; Theorem 4.3, p. 19; Definitions 12–14, p. 51

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # Regularity (Assumption 1), covering numbers (Definition 12) and the quantity `M(γ)`

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Assumption 1 (p. 20), Theorem 4.3
(p. 19), Definitions 12–14 (p. 51), Theorem B.1 (p. 52). -/

/-- `P` is `σ`-smooth with respect to the reference `μ₀` (Assumption 1, p. 20):
`P(z) ≤ (1/σ) μ₀(z)` on the support of `P`.

**Formalization Note.** Stated for measures: `P(A) ≤ (1/σ) μ₀(A)` for every measurable `A`. For
`P` with a density or mass function w.r.t. `μ₀` this is exactly the pointwise bound on the support
of `P` (sets outside the support have `P`-measure 0). -/
def IsSmooth {α : Type*} [MeasurableSpace α] (σ : ℝ) (P μ₀ : Measure α) : Prop :=
  ∀ A, MeasurableSet A → P A ≤ ENNReal.ofReal (1 / σ) * μ₀ A

/-- A density `q` is `L`-Lipschitz under translations in `L¹` (Assumption 1, p. 20):
`‖q(· − z) − q(· − z′)‖₁ ≤ L |z − z′|` for all `z, z′`. -/
def TranslationLipschitz (L : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ z z' : ℝ, ∫⁻ y, ENNReal.ofReal |q (y - z) - q (y - z')| ≤ ENNReal.ofReal (L * |z - z'|)

variable {X : Type*} [MeasurableSpace X]

/-- The law `P_{f,D,Q}` of `(X, Y)` with `X ∼ D`, `ξ ∼ Q` independent and `Y = f(X) + ξ`
(Assumption 1, item 3, p. 20). -/
noncomputable def jointLaw (f : X → ℝ) (D : Measure X) (q : ℝ → ℝ) : Measure (X × ℝ) :=
  (D.prod (noiseLaw q)).map (fun p => (p.1, f p.1 + p.2))

/-- **Assumption 1 (Regularity Conditions)**, p. 20, for the classes `(F, D, Q)` with constants
`(σ, L)` and a known reference distribution `μ` on `X × ℝ` with marginals `μ_X`, `μ_Y`:
1. each `D ∈ D` is `σ`-smooth w.r.t. `μ_X`;
2. each `Q ∈ Q` is `σ`-smooth w.r.t. `μ_Y` and `L`-Lipschitz under translations in `L¹`;
3. each `P_{f,D,Q}`, `(f, D, Q) ∈ F × D × Q`, is `σ²`-smooth w.r.t. `μ`.

**Formalization Note.** The paper's `X ⊆ ℝ^d` is a general measurable space here; Theorems 4.3,
B.1 and Corollary B.2 instantiate it with `ℝ^d`, Lemma C.7 with a bounded subset of `ℝ^d`. The
paper's "(σ, L) = (Ω(1), O(1))" is read as: `σ` and `L` are fixed constants on which the
constants of Theorem 4.3 may depend. -/
structure Assumption1 (F : Set (X → ℝ)) (D : Set (Measure X)) (Q : Set (ℝ → ℝ))
    (μ : Measure (X × ℝ)) (σ L : ℝ) : Prop where
  smooth_D : ∀ ν ∈ D, IsSmooth σ ν (μ.map Prod.fst)
  smooth_Q : ∀ q ∈ Q, IsSmooth σ (noiseLaw q) (μ.map Prod.snd)
  lipschitz_Q : ∀ q ∈ Q, TranslationLipschitz L q
  smooth_P : ∀ f ∈ F, ∀ ν ∈ D, ∀ q ∈ Q, IsSmooth (σ ^ 2) (jointLaw f ν q) μ

/-- **Definition 12 (Covers and covering numbers)**, p. 51: `N(H, d, γ)`, the least size of a
finite `γ`-cover of `H` for the distance `d` (every `h ∈ H` within `d`-distance `γ` of a cover
element).

**Formalization Note.** Valued in `ℕ∞`: it is `⊤` when no finite cover exists, never a junk `0`.
Cover elements are arbitrary elements of the ambient type (external covers, as in Definition 12).
The paper restricts `H` to `[0, 1]`-valued functions; here any family and any
`ℝ≥0∞`-valued distance is allowed, which covers the real-valued class `F` used in Theorem 4.3. -/
noncomputable def coverNum {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) (H : Set α) : ℕ∞ :=
  ⨅ (C : Finset α) (_ : ∀ h ∈ H, ∃ c ∈ C, dist h c ≤ ENNReal.ofReal γ), (C.card : ℕ∞)

/-- The `L¹(μ)` distance `‖f − g‖_{L¹(μ)}` between regressors (Definition 13). -/
noncomputable def l1Dist (μ : Measure X) (f g : X → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal |f x - g x| ∂μ

/-- The `L¹(μ)` distance between selection functions, `μ` a measure on `X × ℝ`. -/
noncomputable def l1DistSel (μ : Measure (X × ℝ)) (s s' : X → ℝ → ℝ) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal |s p.1 p.2 - s' p.1 p.2| ∂μ

/-- Total variation as an `ℝ≥0∞`-valued distance between measures. -/
noncomputable def tvDistE {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ENNReal :=
  ENNReal.ofReal (tvDist μ ν)

/-- Total variation between the noise laws of two densities. -/
noncomputable def tvDistQ (q q' : ℝ → ℝ) : ENNReal :=
  ENNReal.ofReal (tvDist (noiseLaw q) (noiseLaw q'))

/-- The quantity `M(γ) = N_{γ,‖·‖_{L¹(μ_X)}}(F) · N_{γ,‖·‖_{L¹(μ)}}(S) · N_{γ,TV}(D) · N_{γ,TV}(Q)`
of Theorem 4.3 (p. 19). -/
noncomputable def coverProduct (F : Set (X → ℝ)) (S : Set (X → ℝ → ℝ)) (D : Set (Measure X))
    (Q : Set (ℝ → ℝ)) (μ : Measure (X × ℝ)) (γ : ℝ) : ℕ∞ :=
  coverNum (l1Dist (μ.map Prod.fst)) γ F * coverNum (l1DistSel μ) γ S *
    coverNum tvDistE γ D * coverNum tvDistQ γ Q

/-- The selection rate `E[s(X, Y)]` of a tuple, `(X, Y) ∼ P_{f,D,Q}` (Theorem 4.3, p. 19). -/
noncomputable def selectionRate (θ : Tuple X) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal (θ.s p.1 p.2) ∂(jointLaw θ.f θ.D θ.q)

/-- The constant `C = max{3072, 1536 L/σ, 768/σ²}` of Theorem 4.3, pinned by its proof
(pp. 20–22): with `ζ = R(ε)/32`, Theorem B.1 is applied at accuracy `ζ/2 = R(ε)/64`, whose four
scales `σηR/(1536 L)`, `σ²ηR/768`, `ηR/1536`, `ηR/3072` are each at least `ηR(ε)/C`. -/
noncomputable def thm43Constant (σ L : ℝ) : ℝ :=
  max (max 3072 (1536 * L / σ)) (768 / σ ^ 2)

end SelectionBiasReg


