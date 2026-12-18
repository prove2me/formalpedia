-- Prove2me | Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
-- name    : SelectionBiasReg_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:18.866604+00:00
-- url     : https://prove2.me/theorems/f32bf46c-d639-506b-97a3-542045cbd2c1
-- title:
--   Sample-selection model: censored law $C_{f,s,D,Q}$ on $\mathcal X\times(\mathbb R\cup\{\emptyset\})$, tuples, kernels, realizability (Definitions 4–5)
-- statement:
--   A parameter tuple $\theta=(f,s,D,Q)$ consists of a measurable regression function $f:\mathcal X\to\mathbb R$, a jointly measurable selection function $s:\mathcal X\times\mathbb R\to[0,1]$, a covariate law $D$ and a noise law $Q$ with Lebesgue density $q$. The **censored law** $C_{f,s,D,Q}$ (Definition 4) is the law of $(X,\,Y)$ if $U\le s(X,Y)$ and of $(X,\emptyset)$ otherwise, where $X\sim D$, $\xi\sim Q$, $U\sim\mathrm{Unif}(0,1)$ are independent and $Y=f(X)+\xi$. The **observed kernel** is $k_\pi(x,y)=s(x,y)\,q(y-f(x))$, the **propensity score** $p_\theta(x)=\int k_\theta(x,y)\,dy$ and the **selected mean** $m_\theta(x)=\int y\,k_\theta(x,y)\,dy/p_\theta(x)$. A law is **realizable** with respect to $\Theta$ if it is $C_\theta$ for some $\theta\in\Theta$ (Definition 5). The module also defines Cartesian classes $F\times S\times D\times Q$, the standing assumptions of Definition 4 on tuples and classes, versions of conditional probabilities and conditional means, and the censored observation $(X, Y^\star$ if $D=1$ else $\emptyset)$.
--
--   **Formalization Note.** $\mathbb R\cup\{\emptyset\}$ is `Option ℝ` with the σ-algebra pushed forward from the Borel sets by `some`. Noise laws are carried by their Lebesgue densities, as the paper's conditions require.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Definition 4 and Definition 5, p. 13; display p. 16

import Mathlib

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # The sample-selection model (Definitions 4 and 5)

Kher, Lee, Mehrotra and Zampetakis, *Learning-Enabled Estimation: Tight Characterizations under
Sample Selection Biases*, arXiv:2609.38608v1, Definition 4 (p. 13), Definition 5 (p. 13), the
display in the proof of Theorem 4.1 (p. 16) and the kernel notation of pp. 22, 29, 39.

**Formalization Note.** The censored outcome space `ℝ ∪ {∅}` is `Option ℝ`, with `none` the
symbol `∅` ("outcome unobserved", footnote 3, p. 13). Its σ-algebra is the image of the Borel
σ-algebra of `ℝ` under `some`: a set `A ⊆ Option ℝ` is measurable iff `{y | some y ∈ A}` is Borel
(so `{none}` is measurable). Noise laws enter the paper's conditions through their Lebesgue
densities (Conditions 1–3, Theorems 4.1, A.1, Definition 7, Assumption 1); a parameter tuple
therefore carries the density `q` of its noise law `Q`, and `noiseLaw q = q · ν` is the law. -/

/-- The σ-algebra on `Option ℝ` (`= ℝ ∪ {∅}`, `none = ∅`): the image of the Borel σ-algebra of
`ℝ` under `some`. -/
noncomputable instance instMeasurableSpaceOptionReal : MeasurableSpace (Option ℝ) :=
  MeasurableSpace.map some inferInstance

/-- `q` is a Lebesgue probability density on `ℝ`: measurable, pointwise nonnegative, total mass
one. -/
def IsProbDensity (q : ℝ → ℝ) : Prop :=
  Measurable q ∧ (∀ t, 0 ≤ q t) ∧ ∫⁻ t, ENNReal.ofReal (q t) = 1

/-- The noise law `Q = q · ν` with Lebesgue density `q` (`ν` = Lebesgue measure on `ℝ`). -/
noncomputable def noiseLaw (q : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (q t))

/-- The uniform law `Unif(0, 1)` of the auxiliary variable `U` of Definition 4, step 2. -/
noncomputable def unifLaw : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- A selection function (Definition 4): jointly measurable with values in `[0, 1]`. -/
def IsSelector {X : Type*} [MeasurableSpace X] (s : X → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry s) ∧ ∀ x y, s x y ∈ Set.Icc (0 : ℝ) 1

variable {X : Type*} [MeasurableSpace X]

open Classical in
/-- The revealed sample of Definition 4 as a function of `((X, ξ), U)`: with `Y := f X + ξ`, the
econometrician sees `(X, Y)` if `U ≤ s(X, Y)` (that is, `D = 1`) and `(X, ∅)` otherwise. -/
noncomputable def reveal (f : X → ℝ) (s : X → ℝ → ℝ) (p : (X × ℝ) × ℝ) : X × Option ℝ :=
  (p.1.1, if p.2 ≤ s p.1.1 (f p.1.1 + p.1.2) then some (f p.1.1 + p.1.2) else none)

/-- **Definition 4 (Sample-Selection Model)**, p. 13: the censored distribution
`C_{f,s,D,Q}` on `X × (ℝ ∪ {∅})`. Nature draws `X ∼ D`, `ξ ∼ Q`, `U ∼ Unif(0, 1)` independently,
sets `Y := f(X) + ξ`, `D := 1{U ≤ s(X, Y)}`, and reveals `(X, Y)` if `D = 1` and `(X, ∅)`
otherwise; `C_{f,s,D,Q}` is the law of the revealed pair.

**Formalization Note.** Written as the image of the product law `(D ⊗ Q) ⊗ Unif(0,1)` under
`reveal f s`. For measurable `f` and jointly measurable `s` (the standing assumptions of
Definition 4, which every theorem of the mission assumes) this map is measurable, so the image
is the law of the revealed sample; it satisfies the display of p. 16:
`C(A × B) = ∫_A ∫_B s(x,y) Q(y − f(x)) dy D(dx)` and
`C(A × {∅}) = ∫_A (1 − ∫ s(x,y) Q(y − f(x)) dy) D(dx)` when `Q` has density `Q(·)`. -/
noncomputable def censoredLaw (f : X → ℝ) (s : X → ℝ → ℝ) (D : Measure X) (Q : Measure ℝ) :
    Measure (X × Option ℝ) :=
  ((D.prod Q).prod unifLaw).map (reveal f s)

/-- A parameter tuple `θ = (f, s, D, Q)` of Definition 4, with the noise law `Q` given through its
Lebesgue density `q`. -/
structure Tuple (X : Type*) [MeasurableSpace X] where
  /-- the regression function `f : X → ℝ` -/
  f : X → ℝ
  /-- the selection function `s : X × ℝ → [0, 1]` (curried) -/
  s : X → ℝ → ℝ
  /-- the covariate law `D` on `X` -/
  D : Measure X
  /-- the Lebesgue density of the noise law `Q` -/
  q : ℝ → ℝ

/-- The standing assumptions of Definition 4 on one tuple: `f` measurable, `s` a selection function
(jointly measurable, `[0, 1]`-valued), `D` a probability measure, and the noise law has the
Lebesgue density `q`. -/
def Tuple.WellFormed (θ : Tuple X) : Prop :=
  Measurable θ.f ∧ IsSelector θ.s ∧ IsProbabilityMeasure θ.D ∧ IsProbDensity θ.q

/-- The censored law `C_θ = C_{f,s,D,Q}` of a tuple (Definition 4). -/
noncomputable def Tuple.law (θ : Tuple X) : Measure (X × Option ℝ) :=
  censoredLaw θ.f θ.s θ.D (noiseLaw θ.q)

/-- The observed kernel `k_π(x, y) = s(x, y) · Q(y − f(x))` of `π = (f, s, Q)` (Condition 1, p. 15;
display (3), p. 16; p. 22): the density of the observable event `{D = 1, Y ∈ dy}` given `X = x`. -/
def obsKernel (f : X → ℝ) (s : X → ℝ → ℝ) (q : ℝ → ℝ) (x : X) (y : ℝ) : ℝ :=
  s x y * q (y - f x)

/-- The observed kernel of a tuple as a function on `X × ℝ`. -/
def Tuple.kernel (θ : Tuple X) : X × ℝ → ℝ :=
  fun p => obsKernel θ.f θ.s θ.q p.1 p.2

/-- The Cartesian-product joint class `F × S × D × Q` (p. 13). -/
def cartesian (F : Set (X → ℝ)) (S : Set (X → ℝ → ℝ)) (D : Set (Measure X))
    (Q : Set (ℝ → ℝ)) : Set (Tuple X) :=
  {θ | θ.f ∈ F ∧ θ.s ∈ S ∧ θ.D ∈ D ∧ θ.q ∈ Q}

/-- The standing assumptions of Definition 4 on four component classes: regressors measurable,
selectors jointly measurable and `[0, 1]`-valued, covariate laws probability measures, noise laws
given by Lebesgue probability densities. -/
def ClassesWF (F : Set (X → ℝ)) (S : Set (X → ℝ → ℝ)) (D : Set (Measure X))
    (Q : Set (ℝ → ℝ)) : Prop :=
  (∀ f ∈ F, Measurable f) ∧ (∀ s ∈ S, IsSelector s) ∧ (∀ μ ∈ D, IsProbabilityMeasure μ) ∧
    ∀ q ∈ Q, IsProbDensity q

/-- **Definition 5 (Realizability)**, p. 13: `C` is realizable with respect to `Θ` if it is the
censored law of some tuple of `Θ`. -/
def Realizable (Θ : Set (Tuple X)) (C : Measure (X × Option ℝ)) : Prop :=
  ∃ θ ∈ Θ, θ.law = C

/-- The induced propensity score `p_θ(x) = ∫ k_θ(x, y) ν(dy)` (pp. 29, 39), i.e.
`Pr_θ(D = 1 | X = x)`. -/
noncomputable def propensity (θ : Tuple X) (x : X) : ℝ :=
  ∫ y, obsKernel θ.f θ.s θ.q x y

/-- The selected conditional mean `m_θ(x) = (∫ y k_θ(x, y) ν(dy)) / p_θ(x)` (pp. 29, 39), i.e.
`E_θ[Y | X = x, D = 1]` when `p_θ(x) > 0`.

**Formalization Note.** Every statement that uses `selectedMean` restricts to `x` with
`p_θ(x) > 0` (or assumes `p_θ ≥ η > 0` a.e.) and makes the integral finite (finite first moment
of the noise, or a moment bound), as the paper does. -/
noncomputable def selectedMean (θ : Tuple X) (x : X) : ℝ :=
  (∫ y, y * obsKernel θ.f θ.s θ.q x y) / propensity θ x

section Versions

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

/-- `s` is a version of the conditional probability `Pr(E | V = v)`: for every measurable `B`,
`P(E ∩ {V ∈ B}) = ∫_B s d(law V)`. Used for `s⋆(x, y) := Pr(D = 1 | X = x, Y⋆ = y)` (Proposition
5.2, Lemma 5.6, Proposition 5.13, the auction reduction) and `p(x) = Pr(D = 1 | X = x)`. -/
def IsCondProbVersion (P : Measure Ω) (E : Set Ω) (V : Ω → β) (s : β → ℝ) : Prop :=
  ∀ B, MeasurableSet B → P (E ∩ V ⁻¹' B) = ∫⁻ v in B, ENNReal.ofReal (s v) ∂(P.map V)

/-- `m` is a version of the conditional mean `E[Z | V = v, E]` on the event `E`, given a version
`p` of `Pr(E | V = v)`: `Z · 1_E` is integrable and, for every measurable `B`,
`E[Z · 1_E · 1{V ∈ B}] = ∫_B p · m d(law V)`. -/
def IsCondMeanVersion (P : Measure Ω) (E : Set Ω) (V : Ω → β) (Z : Ω → ℝ) (p m : β → ℝ) :
    Prop :=
  Integrable (E.indicator Z) P ∧
    ∀ B, MeasurableSet B → ∫ ω in E ∩ V ⁻¹' B, Z ω ∂P = ∫ v in B, p v * m v ∂(P.map V)

open Classical in
/-- The censored observation `(X, Y⋆ if ω ∈ E else ∅)` built from a latent outcome `Y⋆` and a
selection event `E = {D = 1}`. -/
noncomputable def censorOn (E : Set Ω) (Xv : Ω → X) (Ystar : Ω → ℝ) (ω : Ω) : X × Option ℝ :=
  (Xv ω, if ω ∈ E then some (Ystar ω) else none)

end Versions

end SelectionBiasReg


