-- Prove2me | Definitions.hex_a8.hex_b3.Def_SelectionBiasReg_DNV
-- name    : SelectionBiasReg_DNV
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:40.383482+00:00
-- url     : https://prove2.me/theorems/a8b33765-56b7-59bb-9bde-c05204ceb290
-- title:
--   The Das–Newey–Vella class $\Theta_{DNV}$ (Definition 8, Assumption 2) and the survival-set truncation classes (Example 5.8)
-- statement:
--   For covariates $x=(w,z)\in\mathcal X\subseteq\mathbb R^k\times\mathbb R$: $\mathrm{int}(\mathcal X)$ is nonempty and connected, $\mathcal X=\overline{\mathrm{int}(\mathcal X)}$, $\mathrm{supp}(D_X)=\mathcal X$, $D_X$ has a continuous distribution function, $f(w,z)=g(w)$ with $g\in C^1$, and the propensity score has a $C^1$ version $\tilde p$. For a $C^1$ function $\lambda$, (index) $E[Y\mid X=x,D=1]=f(x)+\lambda(p(x))$ a.e., (rank) $\partial_z\tilde p\ne0$ on $\mathrm{supp}(D_X)$, (positivity) $p>0$ a.e., and (constant) $f(x_0)=0$. $\Theta_{DNV}$ collects the tuples whose induced instance satisfies these conditions. Example 5.8: $\mathcal X=\{0,1\}$, $F_T=F_{lin}$, $Q_T=\{N(0,1)\}$, $D_T=\{D^\star:\mathrm{supp}D^\star=\mathcal X\}$, $S_T$ the indicators of sets with nonempty open sections.
--
--   **Formalization Note.** Smoothness of the a.e.-defined propensity score is imposed on a version that agrees a.e., and $\partial_z$ is taken within $\mathcal X$.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Definition 8, Assumption 2 and $\Theta_{DNV}$, pp. 32–33; Example 5.8, p. 33

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # The Das–Newey–Vella class `Θ_DNV` and the survival-set truncation classes

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Definition 8, Assumption 2 and the class
`Θ_DNV` (pp. 32–33), Example 5.8 (p. 33).

**Formalization Note.** The covariate `x = (w, z) ∈ X ⊆ ℝ^d` with `z ∈ ℝ` is an element of
`ℝ^k × ℝ` (`d = k + 1`); `X` is a subset `Xs` of that space and covariate laws are measures on the
ambient space supported on `Xs`. Conditional probabilities and conditional means are a.e.-defined;
Assumption 2's smoothness requirements on the propensity score are therefore imposed on a version
`p̃` that agrees `D_X`-a.e. with the propensity score (two continuous versions agree on
`supp(D_X) = X`, so the rank condition does not depend on the version chosen). -/

/-- The covariate space `ℝ^k × ℝ` of `x = (w, z)`. -/
abbrev DNVSpace (k : ℕ) := Rd k × ℝ

variable {k : ℕ}

/-- `D_X` has a continuous (multivariate) distribution function `t ↦ D_X({x ≤ t})`
(Assumption 2), with the componentwise order. -/
def HasContinuousCDF (μ : Measure (DNVSpace k)) : Prop :=
  Continuous fun t : DNVSpace k => (μ {x | (∀ i, x.1 i ≤ t.1 i) ∧ x.2 ≤ t.2}).toReal

/-- **Definition 8 and Assumption 2** (p. 32) for a covariate law `μ = D_X`, a regression function
`f`, a version `p` of the propensity score `Pr(D = 1 | X = x)` and a version `m` of the selected
mean `E[Y | X = x, D = 1]`, with common support `Xs`, decomposition `x = (w, z)` and normalization
point `x₀`:
* `int(X)` is nonempty and connected, `X = cl(int(X))`, `supp(D_X) = X`, `D_X` has a continuous
  distribution function;
* `f(w, z) = g(w)` with `g` continuously differentiable (Definition 8);
* the propensity score has a continuously differentiable version `p̃` on `X`, and there is a
  continuously differentiable `λ` with (index) `E[Y | X = x, D = 1] = f(x) + λ(p(x))` for `D_X`-a.e.
  `x`, (rank) `∂p/∂z(w, z) ≠ 0` for every `x ∈ supp(D_X)`, (positivity) `p(x) > 0` `D_X`-a.e.;
* (constant) `f(x₀) = 0` at the known `x₀ ∈ X`.

**Formalization Note.** "`p` is continuously differentiable" on the closed set `X` is
`ContDiffOn ℝ 1 p̃ Xs`, and `∂p/∂z` is the derivative within `Xs` in the direction `(0, 1)`; at
interior points these are the usual notions. The overline of "X = int(X)" lost in the text layer is
the closure (page image of PDF 32). -/
structure DNVConditions (Xs : Set (DNVSpace k)) (x₀ : DNVSpace k) (μ : Measure (DNVSpace k))
    (f p m : DNVSpace k → ℝ) : Prop where
  interior_nonempty : (interior Xs).Nonempty
  interior_connected : IsConnected (interior Xs)
  eq_closure_interior : Xs = closure (interior Xs)
  support_eq : μ.support = Xs
  continuous_cdf : HasContinuousCDF μ
  outcome : ∃ g : Rd k → ℝ, ContDiff ℝ 1 g ∧ ∀ x, f x = g x.1
  x₀_mem : x₀ ∈ Xs
  normalization : f x₀ = 0
  index_rank_positivity : ∃ (pt : DNVSpace k → ℝ) (lam : ℝ → ℝ),
    ContDiffOn ℝ 1 pt Xs ∧ ContDiff ℝ 1 lam ∧ p =ᵐ[μ] pt ∧
    (∀ᵐ x ∂μ, m x = f x + lam (pt x)) ∧
    (∀ x ∈ Xs, fderivWithin ℝ pt Xs x ((0 : Rd k), (1 : ℝ)) ≠ 0) ∧
    (∀ᵐ x ∂μ, 0 < pt x)

/-- The joint class `Θ_DNV` (pp. 32–33): tuples `(f, s, D, Q)` of Definition 4 with `Q` a density
whose induced instance (`f⋆ = f`, `D_X = D`) is of the form in Definition 8 and satisfies
Assumption 2. The induced propensity score is `p_θ` and the induced selected mean is `m_θ`.

**Formalization Note.** The index restriction states an equality of the (finite) conditional mean
`E[Y | X = x, D = 1]`; the class records that this mean exists, i.e. `y ↦ y k_θ(x, y)` is
integrable for `D`-a.e. `x`. -/
def thetaDNV (Xs : Set (DNVSpace k)) (x₀ : DNVSpace k) : Set (Tuple (DNVSpace k)) :=
  {θ | θ.WellFormed ∧ (∀ᵐ x ∂θ.D, Integrable (fun y => y * obsKernel θ.f θ.s θ.q x y)) ∧
    DNVConditions Xs x₀ θ.D θ.f (propensity θ) (selectedMean θ)}

/-! ## Example 5.8 (survival-set truncation), p. 33 -/

/-- The feature space `X = {0, 1} ⊂ ℝ` (`d = 1`) of Example 5.8. -/
abbrev TruncX := ({0, 1} : Set ℝ)

/-- `F_T = F_lin` on `X = {0, 1}`: `x ↦ w x`. -/
def truncF : Set (TruncX → ℝ) :=
  {f | ∃ w : ℝ, ∀ x : TruncX, f x = w * (x : ℝ)}

/-- `Q_T = {N(0, 1)}`. -/
def truncQ : Set (ℝ → ℝ) :=
  {gaussDensity 1}

/-- `D_T = {D⋆ : supp(D⋆) = X}` (probability measures on `X`). -/
def truncD : Set (Measure TruncX) :=
  {μ | IsProbabilityMeasure μ ∧ μ.support = Set.univ}

open Classical in
/-- `S_T = {s_S(x, y) = 1{(x, y) ∈ S} : S ⊆ ℝ^{d+1}, S ∩ ({x} × ℝ) nonempty and open for each x}`
(p. 33); "open" is relative to the line `{x} × ℝ`, i.e. the section `{y : (x, y) ∈ S}` is open in
`ℝ`. -/
def truncS : Set (TruncX → ℝ → ℝ) :=
  {s | ∃ S : Set (ℝ × ℝ), (∀ x : TruncX, {y : ℝ | ((x : ℝ), y) ∈ S}.Nonempty ∧
      IsOpen {y : ℝ | ((x : ℝ), y) ∈ S}) ∧
    s = fun (x : TruncX) (y : ℝ) => if ((x : ℝ), y) ∈ S then (1 : ℝ) else 0}

end SelectionBiasReg


