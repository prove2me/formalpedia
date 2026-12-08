-- Prove2me | Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences
-- name    : CatalyticLorenzRE_Divergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:57.242272+00:00
-- url     : https://prove2.me/theorems/0fc30f39-2caf-5c86-bc57-cd6a8b13b353
-- title:
--   Concrete divergences: Rényi, D_min, D_max, f- and HT divergences (B.27), (19), (21), D⋆ (C.8); Lorenz curve (F.2); layer-cake measure (H.1)-(H.2); convex order; C_ε (D.54); Example 1 pairs
-- statement:
--   * Classical Rényi divergences in bits ([51]): $D_\alpha(p\|q)=\frac1{\alpha-1}\log_2\sum_{q_x>0}p_x^\alpha q_x^{1-\alpha}$, $D_1=\sum_xp_x\log_2(p_x/q_x)$, $D_{\min}=-\log_2q(\operatorname{supp}p)$, $D_{\max}=\log_2\max_{q_x>0}p_x/q_x$; Rényi entropies $H_\alpha$; mixtures $D_\pi=\int D_\alpha d\pi(\alpha)$ for probability measures $\pi$ on $(0,\infty)$.
--   * $D_f(p,q)=\sum_{q_x>0}q_xf(p_x/q_x)$ (B.27); $f''$ (one-sided at 0); the HT integral $\int_0^\infty w(\gamma)(h_A(\gamma)-e(\gamma))d\gamma$ (19), (E.5); $Q_\alpha[h]=1+\alpha(\alpha-1)\int_0^\infty\gamma^{\alpha-2}(h-e)d\gamma$ and $D_\alpha(A)=\log_2Q_\alpha[h_A]/(\alpha-1)$, $D_1(A)=J[h_A]$ (21); mixtures over $\alpha$.
--   * $D_\star=\log_2\frac{2^{D_1}+2^{D_2}}2$ (C.8).
--   * Classical Lorenz curve $L_X(r)=\sup\{\sum\Lambda_xp_x:\Lambda\in[0,1]^n,\sum\Lambda_xq_x=r\}$ (F.2).
--   * Layer-cake measure (H.1)-(H.2): a probability measure on $[0,\infty)$ with $\mu((r,\infty))=\operatorname{Tr}[\sigma\{\rho>r\sigma\}]$ for $r>0$ and the remaining mass at $0$; $\{\rho>r\sigma\}$ is the spectral projection of $\rho-r\sigma$ onto its positive eigenvalues; $\Pi_\sigma$ the support projection. Convex order: $\int\varphi d\mu\ge\int\varphi d\nu$ for every convex $\varphi$ on $[0,\infty)$ integrable for both.
--   * $C_\epsilon=(\rho_\epsilon,\sigma)$, $\sigma=\operatorname{diag}(3/4,1/4)$, $\rho_\epsilon=\begin{pmatrix}3/4&\epsilon/2\\\epsilon/2&1/4\end{pmatrix}$ (D.54); $f(t)=\sqrt{(t-1)^2+1/16}-1/4$ (36); $X=(p,u_4)$, $Y=(q,u_4)$, $Z=(r,u_2)$ of (E.7).
--
--   **Formalization Note** The layer-cake measure is characterized by a predicate (it is determined by its tail and total mass); its existence is a conjunct of `lemma_22`. The Rényi, $D_{\min}$, $D_{\max}$ definitions are not printed in the paper; the standard ones are used.
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 13, p. 13; App. B Remark 1, p. 14; (B.27), p. 15; (C.8), p. 17; (19), (21), p. 4; (D.54), p. 26; (E.4)-(E.7), p. 30; (F.2), p. 31; (H.1)-(H.2), p. 35

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-!
# Concrete divergences, Lorenz curves, layer-cake measures and the explicit examples

Gour, arXiv:2607.01712v4: (19), (21) p. 4; Lemma 13 p. 13; App. B Remark 1 p. 14; (B.27) p. 15;
(C.8) p. 17; (D.54) p. 26; (E.4)-(E.7) p. 30; (F.2) p. 31; (H.1)-(H.2) p. 35; (H.18) p. 36.

* Classical Rényi divergences in bits (standard definitions of [51]; the paper does not print
  them): `D_α(p‖q) = (α-1)⁻¹ log₂ ∑_{qₓ>0} pₓ^α qₓ^{1-α}` for `α ≠ 1`, `D₁ = ∑ₓ pₓ log₂(pₓ/qₓ)`;
  `D_min(p‖q) = -log₂ ∑_{pₓ>0} qₓ`; `D_max(p‖q) = log₂ max_{qₓ>0} pₓ/qₓ`; Rényi entropies
  `H_α(p) = (1-α)⁻¹ log₂ ∑ₓ pₓ^α`, `H₁(p) = -∑ₓ pₓ log₂ pₓ`.
* `renyiMix π X = ∫ D_α(X) dπ(α)` for a probability measure `π` on `(0, ∞)`.
* `fdivCl f X = ∑_{qₓ>0} qₓ f(pₓ/qₓ)`, (B.27).
* `htFdiv w A = ∫₀^∞ w(γ)(h_A(γ) - e(γ)) dγ`; with `w = f''` this is the HT f-divergence (19).
* `Qalpha α h = 1 + α(α-1) ∫₀^∞ γ^{α-2}(h(γ) - e(γ)) dγ` and the HT Rényi divergence
  `htRenyi α A = log₂ Q_α[h_A] / (α - 1)` for `α ≠ 1`, `htRenyi 1 A = J[h_A]` (21).
* `Dstar X = log₂((2^{D₁(X)} + 2^{D₂(X)})/2)`, (C.8).
* `lorenzCl X r = sup{∑ₓ Λₓ pₓ : Λ ∈ [0,1]ⁿ, ∑ₓ Λₓ qₓ = r}`, the classical case of (F.2).
* `IsLayerCake A μ`: `μ` is the layer-cake measure `dμ_{ρ,σ}` of (H.1)-(H.2), a probability
  measure on `[0, ∞)` with tail `μ((r, ∞)) = Tr[σ {ρ > rσ}]` for `r > 0` and the remaining mass
  at `0`; `{ρ > rσ}` is the spectral projection of `ρ - rσ` onto its strictly positive
  eigenvalues.
* `ConvexOrderGE μ ν`: `μ ≻ ν` in convex order, `∫ φ dμ ⩾ ∫ φ dν` for every convex `φ` on
  `[0, ∞)` integrable for both measures.
* `Ceps ε = (ρ_ε, σ)`, `σ = diag(3/4, 1/4)`, `ρ_ε = [[3/4, ε/2], [ε/2, 1/4]]`, (D.54).
* `fEx t = √((t-1)² + 1/16) - 1/4` (36) and the pairs `exX, exY, exZ` of (E.7).
-/

/-- Classical Kullback–Leibler divergence in bits, `∑ₓ pₓ log₂(pₓ/qₓ)` (terms with `pₓ = 0`
vanish). -/
noncomputable def klCl (X : CPair) : ℝ := ∑ x, X.p x * Real.logb 2 (X.p x / X.q x)

/-- Classical Rényi divergence of order `α` in bits: `(α-1)⁻¹ log₂ ∑_{qₓ>0} pₓ^α qₓ^{1-α}` for
`α ≠ 1`, and `D₁ = ` Kullback–Leibler. -/
noncomputable def renyiCl (α : ℝ) (X : CPair) : ℝ :=
  if α = 1 then klCl X
  else (α - 1)⁻¹ * Real.logb 2 (∑ x, if 0 < X.q x then X.p x ^ α * X.q x ^ (1 - α) else 0)

/-- `D_min(p‖q) = -log₂ q(supp p)`. -/
noncomputable def dminCl (X : CPair) : ℝ :=
  -Real.logb 2 (∑ x, if 0 < X.p x then X.q x else 0)

/-- `D_max(p‖q) = log₂ max_{qₓ>0} pₓ/qₓ`. -/
noncomputable def dmaxCl (X : CPair) : ℝ :=
  Real.logb 2 (⨆ x : {x : Fin X.n // 0 < X.q x}, X.p x / X.q x)

/-- Rényi entropy of order `α` in bits: `(1-α)⁻¹ log₂ ∑ₓ pₓ^α` (`α ≠ 1`), Shannon entropy at
`α = 1`. -/
noncomputable def renyiEntropy (α : ℝ) {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  if α = 1 then -∑ x, p x * Real.logb 2 (p x)
  else (1 - α)⁻¹ * Real.logb 2 (∑ x, p x ^ α)

/-- A probability mixture of classical Rényi divergences, `D_π = ∫ D_α dπ(α)`. -/
noncomputable def renyiMix (π : Measure ℝ) (X : CPair) : ℝ := ∫ α, renyiCl α X ∂π

/-- `π` is a probability measure on `(0, ∞)`. -/
def IsProbOnPos (π : Measure ℝ) : Prop := IsProbabilityMeasure π ∧ π (Set.Iic 0) = 0

/-- Classical f-divergence, (B.27): `D_f(p,q) = ∑_{qₓ>0} qₓ f(pₓ/qₓ)`. -/
noncomputable def fdivCl (f : ℝ → ℝ) (X : CPair) : ℝ :=
  ∑ x, if 0 < X.q x then X.q x * f (X.p x / X.q x) else 0

/-- The second derivative of `f` on `[0, ∞)` (one-sided at `0`). -/
noncomputable def d2 (f : ℝ → ℝ) : ℝ → ℝ :=
  derivWithin (derivWithin f (Set.Ici 0)) (Set.Ici 0)

/-- The hockey-stick integral `∫₀^∞ w(γ)(h_A(γ) - e(γ)) dγ`; with `w = f''` it is the HT
f-divergence (19), (E.5). -/
noncomputable def htFdiv (w : ℝ → ℝ) (A : Pair) : ℝ :=
  ∫ γ in Set.Ioi (0 : ℝ), w γ * (A.hockey γ - trivCurve γ)

/-- `Q_α[h] = 1 + α(α-1) ∫₀^∞ γ^{α-2}(h(γ) - e(γ)) dγ`, (21). -/
noncomputable def Qalpha (α : ℝ) (h : ℝ → ℝ) : ℝ :=
  1 + α * (α - 1) * ∫ γ in Set.Ioi (0 : ℝ), γ ^ (α - 2) * (h γ - trivCurve γ)

/-- The HT Rényi divergence (21): `D_α(A) = log₂ Q_α[h_A] / (α - 1)` for `α ≠ 1`, and
`D₁(A) = J[h_A]` (Frenkel's form (11) of Umegaki relative entropy). -/
noncomputable def htRenyi (α : ℝ) (A : Pair) : ℝ :=
  if α = 1 then Jfun A.hockey else Real.logb 2 (Qalpha α A.hockey) / (α - 1)

/-- A probability mixture of HT Rényi divergences, `∫ D_α dπ(α)`. -/
noncomputable def htRenyiMix (π : Measure ℝ) (A : Pair) : ℝ := ∫ α, htRenyi α A ∂π

/-- `D⋆(p‖q) = log₂((2^{D₁(p‖q)} + 2^{D₂(p‖q)})/2)`, (C.8). -/
noncomputable def Dstar (X : CPair) : ℝ :=
  Real.logb 2 (((2 : ℝ) ^ renyiCl 1 X + (2 : ℝ) ^ renyiCl 2 X) / 2)

/-- The classical Lorenz curve, (F.2): `L_X(r) = sup{∑ₓ Λₓ pₓ : Λ ∈ [0,1]ⁿ, ∑ₓ Λₓ qₓ = r}`. -/
noncomputable def lorenzCl (X : CPair) (r : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ Λ : Fin X.n → ℝ, (∀ x, Λ x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∑ x, Λ x * X.q x = r ∧ v = ∑ x, Λ x * X.p x}

/-- The spectral projection `{M > 0}` onto the strictly positive eigenvalues of `M`. -/
noncomputable def posProj {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) M

/-- The support projection `Π_σ`. -/
noncomputable def suppProj {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x ≠ 0 then (1 : ℝ) else 0) σ

/-- `μ` is the layer-cake Stieltjes measure `dμ_{ρ,σ}` of (H.1)-(H.2): a probability measure on
`[0, ∞)` whose tail is `μ((r, ∞)) = Tr[σ {ρ > rσ}]` for every `r > 0`, the remaining mass sitting
at the origin. -/
def IsLayerCake (A : Pair) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
    ∀ r : ℝ, 0 < r → μ (Set.Ioi r) =
      ENNReal.ofReal ((A.σ * posProj (A.ρ - (r : ℂ) • A.σ)).trace.re)

/-- Convex order `μ ≻ ν` of measures on `[0, ∞)`: `∫ φ dμ ⩾ ∫ φ dν` for every convex
`φ : [0, ∞) → ℝ` integrable for both. -/
def ConvexOrderGE (μ ν : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) φ → Integrable φ μ → Integrable φ ν →
    ∫ x, φ x ∂ν ≤ ∫ x, φ x ∂μ

/-- `ρ_ε = [[3/4, ε/2], [ε/2, 1/4]]`, (D.54). -/
noncomputable def rhoEps (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 / 4 : ℂ), ((ε / 2 : ℝ) : ℂ); ((ε / 2 : ℝ) : ℂ), 1 / 4]

/-- `σ = diag(3/4, 1/4)`, (D.54). -/
noncomputable def sigmaQ : Matrix (Fin 2) (Fin 2) ℂ := !![(3 / 4 : ℂ), 0; 0, 1 / 4]

/-- The qubit pair `C_ε = (ρ_ε, σ)` of (D.54). -/
noncomputable def Ceps (ε : ℝ) : Pair := qubitPair (rhoEps ε) sigmaQ

/-- The function (36): `f(t) = √((t-1)² + 1/16) - 1/4`. -/
noncomputable def fEx (t : ℝ) : ℝ := Real.sqrt ((t - 1) ^ 2 + 1 / 16) - 1 / 4

/-- `X = (p, u₄)`, `p = (1/2, 1/4, 1/4, 0)`, (E.7). -/
noncomputable def exX : CPair := ⟨4, ![1 / 2, 1 / 4, 1 / 4, 0], unif 4⟩

/-- `Y = (q, u₄)`, `q = (2/5, 2/5, 1/10, 1/10)`, (E.7). -/
noncomputable def exY : CPair := ⟨4, ![2 / 5, 2 / 5, 1 / 10, 1 / 10], unif 4⟩

/-- `Z = (r, u₂)`, `r = (3/5, 2/5)`, (E.7). -/
noncomputable def exZ : CPair := ⟨2, ![3 / 5, 2 / 5], unif 2⟩

end CatalyticLorenzRE


