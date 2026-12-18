-- Prove2me | Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
-- name    : SelectionBiasReg_Estimation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:51.112141+00:00
-- url     : https://prove2.me/theorems/06514c4b-ec1f-5ad8-ab3e-d5149f1712a2
-- title:
--   Total variation, discrepancy $d_D$ (Definition 7) and Condition 2 (corrected: rate function codomain)
-- statement:
--   $d_{TV}(\mu,\nu)=\sup_E|\mu(E)-\nu(E)|$. The **discrepancy** (Definition 7) is $d_D(\pi,\pi')=\iint|s(x,y)Q(y-f(x))-s'(x,y)Q'(y-f'(x))|\,dD(x)\,dy$. **Condition 2**: $\Theta$ satisfies the estimation condition with rate $R$ if $R\ge 0$ on $[0,\infty)$ and, for every ordered pair $\theta=(f,s,D,Q),\theta'=(f',s',D',Q')\in\Theta$ and every $\varepsilon\ge0$, $E_{X\sim D}|f(X)-f'(X)|\ge\varepsilon$ implies $d_{TV}(D,D')+d_D(\pi_\theta,\pi_{\theta'})\ge R(\varepsilon)$.
--
--   **Formalization Note (correction R1).** The paper prints $R:\mathbb R_{\ge0}\to(0,1)$. With $\theta=\theta'$ and $\varepsilon=0$ the premise holds and the conclusion $0\ge R(0)>0$ fails, so no nonempty class satisfies the printed condition. The paper's own rates have $R(0)=0$ (Lemma C.6, p. 58) and are unbounded (Theorem 5.14, p. 40), so the codomain is taken to be $\mathbb R_{\ge0}$. Integrals are extended-nonnegative.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Definitions 6–7 and Condition 2, p. 18; Definition 13, p. 51

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # Estimation: total variation, discrepancy (Definition 7), Condition 2 (corrected)

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Definitions 6–7 and Condition 2
(p. 18), Definition 13 (p. 51).

**Formalization Note (correction R1).** The paper prints the rate function of Condition 2 with
codomain `R : ℝ≥0 → (0, 1)` and requires the implication for *every* `ε ≥ 0`. Taking `θ = θ′`
and `ε = 0` makes the premise `E|f − f| = 0 ≥ 0` true and the conclusion `0 ≥ R(0) > 0` false, so
no nonempty class satisfies the printed condition. The paper's own rates have `R(0) = 0`
(Lemma C.6, p. 58: "R(0) := 0") and are unbounded (Theorem 5.14's `R_IV(ε) ∝ ε²`, p. 40). The
condition is therefore stated with `R : ℝ≥0 → ℝ≥0` (nonnegative on `[0, ∞)`, values otherwise
unrestricted). -/

/-- Total variation distance `d_TV(μ, ν) = sup_E |μ(E) − ν(E)|` over measurable `E`
(Definition 13, p. 51: half the `L¹` distance of the densities, equivalently this supremum).

**Formalization Note.** Used only for probability measures, for which the family is bounded by 1. -/
noncomputable def tvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  ⨆ E : {E : Set α // MeasurableSet E}, |(μ E.1).toReal - (ν E.1).toReal|

variable {X : Type*} [MeasurableSpace X]

/-- **Definition 7 (Discrepancy)**, p. 18: for a covariate law `D` and `π = (f, s, Q)`,
`π′ = (f′, s′, Q′)`, `d_D(π, π′) = ∫∫ |s(x,y) Q(y − f(x)) − s′(x,y) Q′(y − f′(x))| dD(x) dy`.

**Formalization Note.** An extended-nonnegative (lower Lebesgue) integral, so no integrability
convention is involved; it is at most 2 for selection functions and probability densities. -/
noncomputable def discrepancy (μ : Measure X) (f : X → ℝ) (s : X → ℝ → ℝ) (q : ℝ → ℝ)
    (f' : X → ℝ) (s' : X → ℝ → ℝ) (q' : ℝ → ℝ) : ENNReal :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal |obsKernel f s q x y - obsKernel f' s' q' x y| ∂volume ∂μ

/-- The `L¹(D)` separation `E_{X∼D} |f(X) − f′(X)|` of Definition 6 (p. 18), as an
extended-nonnegative integral. -/
noncomputable def l1Sep (μ : Measure X) (f f' : X → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal |f x - f' x| ∂μ

/-- **Condition 2 (Estimation condition), corrected codomain**, p. 18: `Θ` satisfies the
estimation condition with rate function `R` if `R ≥ 0` on `[0, ∞)` and, for every ordered pair
`θ = (f, s, D, Q), θ′ = (f′, s′, D′, Q′) ∈ Θ` and every `ε ≥ 0`, `E_{X∼D}|f(X) − f′(X)| ≥ ε`
implies `d_TV(D, D′) + d_D(π_θ, π_θ′) ≥ R(ε)`.

**Formalization Note.** Correction R1 (see the module note): the printed codomain `(0, 1)` is
replaced by `ℝ≥0`; `R` is a real function required to be nonnegative on `[0, ∞)`, and only its
values there enter. The comparison is made in `ℝ≥0∞`, where every term is finite for
well-formed tuples. -/
def Condition2 (Θ : Set (Tuple X)) (R : ℝ → ℝ) : Prop :=
  (∀ ε : ℝ, 0 ≤ ε → 0 ≤ R ε) ∧
    ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ ε : ℝ, 0 ≤ ε →
      ENNReal.ofReal ε ≤ l1Sep θ.D θ.f θ'.f →
        ENNReal.ofReal (R ε) ≤
          ENNReal.ofReal (tvDist θ.D θ'.D) + discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q

end SelectionBiasReg


