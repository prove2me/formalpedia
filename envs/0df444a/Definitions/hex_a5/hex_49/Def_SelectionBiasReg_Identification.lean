-- Prove2me | Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
-- name    : SelectionBiasReg_Identification
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:53.562872+00:00
-- url     : https://prove2.me/theorems/a54933ef-cb77-5c06-ac35-1038b5cc057e
-- title:
--   Identification and estimation (Problem 1), Condition 1, selector identifiability (Definition 11) and Condition 3
-- statement:
--   $\Theta$ **enables identification** of $f^\star$ if some map $\psi$ on censored laws satisfies $\psi(C_\theta)=f$ $D$-a.e. for every $\theta=(f,s,D,Q)\in\Theta$. $\Theta$ **enables estimation** (Problem 1.2) if some measurable algorithm, given $n\ge1$ i.i.d. samples $S$ from $C_\theta$, outputs $f_S$ with $E_{S\sim C_\theta^n}E_{X\sim D}|f_S(X)-f(X)|\le\varepsilon(n)$ for every $\theta\in\Theta$, for some rate $\varepsilon(n)\to0$. **Condition 1**: for any two tuples of $\Theta$ with the same covariate law $D$ and $D(\{f\ne f'\})>0$, the kernels $s(x,y)Q(y-f(x))$ and $s'(x,y)Q'(y-f'(x))$ are not equal $(D\otimes\nu)$-a.e. **Definition 11**: selectors are identifiable over $F\times S\times D\times Q$ if a map $\psi_S$ satisfies $\psi_S(C_\theta)=s$ $(D\otimes\nu)$-a.e. for every tuple. **Condition 3**: for every $D$, every $s,s'$ differing on a $(D\otimes\nu)$-positive set and all $f,f',Q,Q'$, the kernels are not equal $(D\otimes\nu)$-a.e.
--
--   **Formalization Note.** The maps $\psi,\psi_S$ are arbitrary functions (no measurability), defined on all measures. The estimation algorithm is jointly measurable in the sample and the point, so that $E_{S\sim C^n}$ is an expectation; both expectations are extended-nonnegative integrals.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Problem 1, pp. 13–14; Condition 1, p. 15; Definition 11 and Condition 3, p. 49

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # Identification: Problem 1, Condition 1, Definition 11, Condition 3

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Problem 1 (pp. 13–14), Condition 1
(p. 15), Definition 11 and Condition 3 (p. 49). `ν` is Lebesgue measure on `ℝ` (`volume`). -/

variable {X : Type*} [MeasurableSpace X]

/-- **Problem 1.1 (Identification)**, pp. 13–14: `Θ` enables identification of `f⋆` if there is a
deterministic map `ψ` from censored distributions to regressors with `ψ(C_{f,s,D,Q}) = f`
`D`-a.e. for every `(f, s, D, Q) ∈ Θ`.

**Formalization Note.** `ψ` is an arbitrary function (no measurability or computability), defined
on all measures on `X × (ℝ ∪ {∅})`; its values off the realizable laws are irrelevant, so this
is the paper's map on realizable distributions. -/
def EnablesIdentification (Θ : Set (Tuple X)) : Prop :=
  ∃ ψ : Measure (X × Option ℝ) → (X → ℝ), ∀ θ ∈ Θ, ψ θ.law =ᵐ[θ.D] θ.f

/-- **Problem 1.2 (Estimation)**, p. 14: `Θ` enables estimation of `f⋆` if there is an algorithm
that, given `n ≥ 1` i.i.d. samples `S` from `C = C_{f,s,D⋆,Q}`, outputs an estimate `f_S` such
that, uniformly over every `(f, s, D⋆, Q) ∈ Θ`, `E_{S∼Cⁿ} E_{X∼D⋆} |f_S(X) − f(X)| ≤ ε(n)` for some
error rate `ε(·)` with `lim_{n→∞} ε(n) = 0`.

**Formalization Note.** The algorithm is a family `est n : (X × (ℝ ∪ {∅}))ⁿ → (X → ℝ)`, jointly
measurable in the sample and the point (so that the expectation over `S` is the expectation of a
random variable, as the paper's `E_{S∼Cⁿ}` presupposes); both expectations are
extended-nonnegative integrals, so no integrability convention is involved. -/
def EnablesEstimation (Θ : Set (Tuple X)) : Prop :=
  ∃ (est : (n : ℕ) → (Fin n → X × Option ℝ) → (X → ℝ)) (rate : ℕ → ℝ),
    (∀ n, Measurable (Function.uncurry (est n))) ∧
    Filter.Tendsto rate Filter.atTop (nhds 0) ∧
    ∀ θ ∈ Θ, ∀ n : ℕ, 1 ≤ n →
      ∫⁻ S, ∫⁻ x, ENNReal.ofReal |est n S x - θ.f x| ∂θ.D ∂(Measure.pi fun _ : Fin n => θ.law)
        ≤ ENNReal.ofReal (rate n)

/-- **Condition 1 (Identifiability condition)**, p. 15: for every two tuples
`(f, s, D⋆, Q), (f′, s′, D⋆, Q′) ∈ Θ` with the same covariate law and
`D⋆({x : f(x) ≠ f′(x)}) > 0`, the observed kernels `s(x,y) Q(y − f(x))` and
`s′(x,y) Q′(y − f′(x))` are not equal `(D⋆ ⊗ ν)`-a.e.

**Formalization Note.** The paper quantifies over `D⋆ ∈ D`, `f, f′ ∈ F`, `s, s′ ∈ S`,
`Q, Q′ ∈ Q` with both tuples in `Θ`; this is the same as quantifying over pairs of tuples of `Θ`
with equal covariate law. Noise laws are represented by their densities (the condition's standing
hypothesis). -/
def Condition1 (Θ : Set (Tuple X)) : Prop :=
  ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ.D = θ'.D → 0 < θ.D {x | θ.f x ≠ θ'.f x} →
    ¬ (θ.kernel =ᵐ[θ.D.prod volume] θ'.kernel)

/-- **Definition 11 (Identifiable selector)**, p. 49: selectors are identifiable from censored
data over the Cartesian class `F × S × D × Q` if there is a deterministic map `ψ_S` with
`ψ_S(C_{f,s,D,Q}) = s` `(D ⊗ ν)`-a.e. for every `(f, s, D, Q) ∈ F × S × D × Q`.

**Formalization Note.** `ψ_S` is an arbitrary map into functions `X → ℝ → ℝ`; the paper's map into
`S` gives one, and conversely an a.e.-correct value can be replaced by the matching element of
`S`. "`s⋆` is not identifiable from censored distributions realizable with respect to `Θ₀`"
(Theorems 5.1, C.4, Lemma C.8) is the negation of this predicate. -/
def SelectorIdentifiable (F : Set (X → ℝ)) (S : Set (X → ℝ → ℝ)) (D : Set (Measure X))
    (Q : Set (ℝ → ℝ)) : Prop :=
  ∃ ψ : Measure (X × Option ℝ) → (X → ℝ → ℝ), ∀ θ ∈ cartesian F S D Q,
    Function.uncurry (ψ θ.law) =ᵐ[θ.D.prod volume] Function.uncurry θ.s

/-- **Condition 3 (s-identifiability condition)**, p. 49: for every `D ∈ D`, every `s, s′ ∈ S`
with `(D ⊗ ν)({(x, y) : s(x, y) ≠ s′(x, y)}) > 0`, every `f, f′ ∈ F` and every `Q, Q′ ∈ Q`, the
observed kernels `s(x,y) Q(y − f(x))` and `s′(x,y) Q′(y − f′(x))` are not equal `(D ⊗ ν)`-a.e. -/
def Condition3 (F : Set (X → ℝ)) (S : Set (X → ℝ → ℝ)) (D : Set (Measure X))
    (Q : Set (ℝ → ℝ)) : Prop :=
  ∀ μ ∈ D, ∀ s ∈ S, ∀ s' ∈ S, 0 < (μ.prod volume) {p : X × ℝ | s p.1 p.2 ≠ s' p.1 p.2} →
    ∀ f ∈ F, ∀ f' ∈ F, ∀ q ∈ Q, ∀ q' ∈ Q,
      ¬ ((fun p : X × ℝ => obsKernel f s q p.1 p.2) =ᵐ[μ.prod volume]
          (fun p : X × ℝ => obsKernel f' s' q' p.1 p.2))

end SelectionBiasReg


