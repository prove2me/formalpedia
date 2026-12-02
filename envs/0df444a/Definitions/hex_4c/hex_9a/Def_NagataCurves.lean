-- Prove2me | Definitions.hex_4c.hex_9a.Def_NagataCurves
-- name    : NagataCurves
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T09:25:41.675993+00:00
-- url     : https://prove2.me/theorems/4c9a597c-df7c-5a4e-8333-98e82e41281c
-- title:
--   Effective plane curves, their degree and multiplicity, and very general points (OpenAI's Nagata challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/Nagata.lean` (openai/math, result family 039) that are not already published as the bundle `Def_Nagata`, which this one imports together with the published theorem [`OAI.Nagata.Workers.W30.exists_positive_degree_equation_of_homogeneous_cycle`](https://prove2.me/theorems/4e1f30ca-71a6-4343-b765-f42b8bf48600); every definition elaborates to the same term as in the challenge file. The paper's setting, p. 1: “We first work over $\mathbb{C}$. Let $U_r = \{(p_1, \dots, p_r) \in (\mathbb{P}^2_{\mathbb{C}})^r : p_i \ne p_j \text{ for } i \ne j\}$. A nonzero effective plane curve is the zero divisor of a nonzero homogeneous form of degree $d \ge 1$. Its multiplicity at a point is the order of that form in the regular local ring. Components may repeat. The phrase *very general* in the following theorem means the complement of one countable union of proper closed subsets, chosen simultaneously for all degrees and multiplicity vectors.” And on p. 3: “The order of a section is the order of its scalar expression in a local frame.” “In local coordinates, order at least $m$ means that every Taylor coefficient of total degree less than $m$ vanishes.” “Here and below the multiplicity of a form is the multiplicity of its zero divisor.”
--
--   **Points and closed sets** (from `Def_Nagata`). A plane point is a point of $\mathbb{P}^2(\mathbb{C})$ (`PlanePoint`), and `OrderedDistinctPoints r` is the set of injective $r$-tuples of plane points, the paper's $U_r$. A set of such tuples is Zariski closed (`IsConfigurationZariskiClosed`) when it is the restriction to distinct tuples of a subset of $(\mathbb{P}^2)^r$ that is the common zero set of a family of multihomogeneous polynomials in the $3r$ coordinates, each vanishing at a tuple when it is zero on all choices of representative vectors.
--
--   **Order at a point** (from `Def_Nagata`). In an affine chart $x_c \neq 0$ the form is dehomogenized (the variable $x_c$ set to $1$) and the point has affine coordinates `chartCoordinates`. `multiplicityAtLeast F p m` says that in every chart containing $p$ the dehomogenized form lies in the $m$-th power of the maximal ideal of polynomials vanishing at $p$. For a nonzero polynomial, `ordinaryMultiplicity` is the least total degree of a monomial of the polynomial after translating the point to the origin.
--
--   **Forms** (`W16.NonzeroHomogeneousForm d`). A nonzero homogeneous polynomial of degree $d$ in three variables over $\mathbb{C}$. The bundle also records that dehomogenizing a nonzero homogeneous form in any chart gives a nonzero polynomial.
--
--   **Effective plane curves** (`Workers.W10.EffectivePlaneCurve`). A nonzero finitely supported function from ideals of $\mathbb{C}[x_0,x_1,x_2]$ to $\mathbb{N}$ whose support consists of nonzero principal prime homogeneous ideals: a formal sum of irreducible plane curves with multiplicities, so reducible and non-reduced curves are included. The published theorem imported above gives, for each such cycle, a nonzero homogeneous polynomial of positive degree whose factorization yields exactly this cycle; `curveEquation` chooses one, `curveDegree` is its total degree, and `curveForm` is it as a form.
--
--   **Multiplicity of a curve** (`W15.curveOrdinaryMultiplicity C p`). The ordinary multiplicity of the chosen equation of $C$, dehomogenized in a chosen chart containing $p$, at the affine coordinates of $p$ (`ProjectiveGeometry.formOrdinaryMultiplicity`).
--
--   **Nagata's inequality** (`FullNagata`). For every $r \ge 10$ there is a sequence $E_0, E_1, \dots$ of subsets of $U_r$, each Zariski closed and not all of $U_r$, such that some tuple lies in none of them, and for every tuple in none of them, every $d \ge 1$, every nonzero homogeneous polynomial $F$ of degree $d$ and every $m_1, \dots, m_r \in \mathbb{N}$ with `multiplicityAtLeast F p_i m_i` for all $i$: $\sum_i m_i < d\sqrt{r}$. This is the statement of the milestone of this mission, in the coordinate formulation.
--
--   *Formalization note.* The multiplicity of a curve is read from its chosen equation in one chosen affine chart containing $p$; no declaration of this bundle states that other charts containing $p$ give the same number. The bundle defines nothing for the paper's property $\mathsf{U}_r(d,m)$ (p. 3), the multipoint Seshadri constant (pp. 1–2), or the objects of the proof overview (theta bases, exponent pairs, the limiting matrix, rows and the polygon; pp. 2–3).
-- source:
--   OpenAI, Nagata's conjecture for plane curves, OpenAI Math Release preprint, September 23, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nagatas-Conjecture-for-Plane-Curves-September-23-2026/main.pdf, p. 1, §1 (effective plane curves, multiplicity, very general points); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Nagata.lean (result family 039), Apache License 2.0

import Definitions.hex_e1.hex_88.Def_Nagata
import Theorems.hex_4e.hex_1f.Thm_OAI_Nagata_Workers_W30_exists_positive_degree_equation_of_homogeneous_cycle

namespace OAI

noncomputable section

open scoped BigOperators

namespace Nagata.W16

abbrev PlanePolynomial := MvPolynomial (Fin 3) ℂ

structure NonzeroHomogeneousForm (degree : ℕ) where
  polynomial : PlanePolynomial
  homogeneous : polynomial.IsHomogeneous degree
  nonzero : polynomial ≠ 0

theorem homogeneous_eval_scale {Variables Coefficient : Type*} [CommSemiring Coefficient]
    {polynomial : MvPolynomial Variables Coefficient} {degree : ℕ}
    (homogeneous : polynomial.IsHomogeneous degree)
    (coordinates : Variables → Coefficient) (scalar : Coefficient) :
    MvPolynomial.eval (fun index => scalar * coordinates index) polynomial =
      scalar ^ degree * MvPolynomial.eval coordinates polynomial := by
  classical
  simp only [MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro exponent supported
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← homogeneous.degree_eq_sum_deg_support supported]
  ac_rfl

open Nagata.ProjectiveGeometry

theorem eval_dehomogenize (chart : Fin 3) (polynomial : PlanePolynomial)
    (coordinates : ChartVariables chart → ℂ) :
    MvPolynomial.eval coordinates (dehomogenize chart polynomial) =
      MvPolynomial.eval
        (fun index => if equal : index = chart then 1 else coordinates ⟨index, equal⟩)
        polynomial := by
  classical
  unfold dehomogenize
  rw [← MvPolynomial.eval_assoc]
  apply congrArg (fun values : Fin 3 → ℂ => MvPolynomial.eval values polynomial)
  funext index
  by_cases equal : index = chart <;> simp [equal, Function.comp_apply]

theorem eval_dehomogenize_normalized {degree : ℕ} {polynomial : PlanePolynomial}
    (homogeneous : polynomial.IsHomogeneous degree) (chart : Fin 3)
    (coordinates : Fin 3 → ℂ) (chart_nonzero : coordinates chart ≠ 0) :
    MvPolynomial.eval (fun index : ChartVariables chart => coordinates index.val / coordinates chart)
        (dehomogenize chart polynomial) =
      (coordinates chart)⁻¹ ^ degree * MvPolynomial.eval coordinates polynomial := by
  classical
  rw [eval_dehomogenize]
  have normalized :
      (fun index : Fin 3 => if equal : index = chart then (1 : ℂ)
        else coordinates index / coordinates chart) =
        fun index => (coordinates chart)⁻¹ * coordinates index := by
    funext index
    by_cases equal : index = chart
    · subst index
      simp [chart_nonzero]
    · simp [equal, div_eq_mul_inv, mul_comm]
  rw [normalized]
  exact homogeneous_eval_scale homogeneous coordinates (coordinates chart)⁻¹

theorem eval_eq_zero_of_dehomogenize_eq_zero {degree : ℕ} {polynomial : PlanePolynomial}
    (homogeneous : polynomial.IsHomogeneous degree) (chart : Fin 3)
    (chart_zero : dehomogenize chart polynomial = 0)
    (coordinates : Fin 3 → ℂ) (chart_nonzero : coordinates chart ≠ 0) :
    MvPolynomial.eval coordinates polynomial = 0 := by
  have evaluated := congrArg
    (MvPolynomial.eval (fun index : ChartVariables chart => coordinates index.val / coordinates chart))
    chart_zero
  rw [eval_dehomogenize_normalized homogeneous chart coordinates chart_nonzero, map_zero] at evaluated
  exact (mul_eq_zero.mp evaluated).resolve_left (pow_ne_zero degree (inv_ne_zero chart_nonzero))

theorem eq_zero_of_dehomogenize_eq_zero {degree : ℕ} {polynomial : PlanePolynomial}
    (homogeneous : polynomial.IsHomogeneous degree) (chart : Fin 3)
    (chart_zero : dehomogenize chart polynomial = 0) : polynomial = 0 := by
  have multiplied : MvPolynomial.X chart * polynomial = 0 := by
    apply ((MvPolynomial.isHomogeneous_X ℂ chart).mul homogeneous).eq_zero_of_forall_eval_eq_zero
    intro coordinates
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    by_cases chart_nonzero : coordinates chart = 0
    · simp [chart_nonzero]
    · rw [eval_eq_zero_of_dehomogenize_eq_zero homogeneous chart chart_zero coordinates chart_nonzero,
          mul_zero]
  exact (mul_eq_zero.mp multiplied).resolve_left (MvPolynomial.X_ne_zero chart)

theorem dehomogenize_ne_zero {degree : ℕ} {polynomial : PlanePolynomial}
    (homogeneous : polynomial.IsHomogeneous degree) (nonzero : polynomial ≠ 0)
    (chart : Fin 3) : ProjectiveGeometry.dehomogenize chart polynomial ≠ 0 := by
  intro chart_zero
  exact nonzero (eq_zero_of_dehomogenize_eq_zero homogeneous chart chart_zero)

end Nagata.W16

namespace Nagata.Workers.W10

open Nagata.Workers.W30 Nagata.W16

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Nonzero finite cycles of homogeneous prime plane ideals, with natural weights. -/
def EffectivePlaneCurve := {cycle : Ideal TernaryPolynomial →₀ ℕ //
  cycle ≠ 0 ∧ ∀ ideal ∈ cycle.support,
    ideal.IsPrime ∧ ideal ≠ ⊥ ∧ ideal.IsPrincipal ∧
      ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ)}

/-- An equation realizing the entire cycle, including repeated components. -/
def curveEquation (curve : EffectivePlaneCurve) : TernaryPolynomial :=
  Classical.choose (exists_positive_degree_equation_of_homogeneous_cycle
    curve.val curve.property.1 curve.property.2)

theorem curveEquation_spec (curve : EffectivePlaneCurve) :
    curveEquation curve ≠ 0 ∧
      (curveEquation curve).IsHomogeneous (curveEquation curve).totalDegree ∧
      0 < (curveEquation curve).totalDegree ∧ equationIdealCycle (curveEquation curve) = curve.val :=
  Classical.choose_spec (exists_positive_degree_equation_of_homogeneous_cycle
    curve.val curve.property.1 curve.property.2)

theorem curveEquation_nonzero (curve : EffectivePlaneCurve) : curveEquation curve ≠ 0 :=
  (curveEquation_spec curve).1

def curveDegree (curve : EffectivePlaneCurve) : ℕ := (curveEquation curve).totalDegree

theorem curveEquation_homogeneous (curve : EffectivePlaneCurve) :
    (curveEquation curve).IsHomogeneous (curveDegree curve) :=
  (curveEquation_spec curve).2.1

def curveForm (curve : EffectivePlaneCurve) : NonzeroHomogeneousForm (curveDegree curve) :=
  ⟨curveEquation curve, curveEquation_homogeneous curve, curveEquation_nonzero curve⟩

end Nagata.Workers.W10

namespace Nagata.ProjectiveGeometry

def formOrdinaryMultiplicity {degree : ℕ} (form : W16.NonzeroHomogeneousForm degree)
    (point : PlanePoint) : ℕ :=
  let chart := Classical.choose (chart_exists point)
  AffineMultiplicity.ordinaryMultiplicity (chartCoordinates chart point)
    (dehomogenize chart form.polynomial)
    (W16.dehomogenize_ne_zero form.homogeneous form.nonzero chart)

end Nagata.ProjectiveGeometry

namespace Nagata.W15

open Nagata.Workers.W10 Nagata.ProjectiveGeometry

def curveOrdinaryMultiplicity (curve : EffectivePlaneCurve) (point : PlanePoint) : ℕ :=
  formOrdinaryMultiplicity (curveForm curve) point

end Nagata.W15

namespace Nagata

open ProjectiveGeometry

def FullNagata : Prop :=
  ∀ count : ℕ, 10 ≤ count →
    ∃ exceptional : ℕ → Set (OrderedDistinctPoints count),
      (∀ index, IsConfigurationZariskiClosed (exceptional index) ∧
        exceptional index ≠ Set.univ) ∧
      (∃ points : OrderedDistinctPoints count, ∀ index, points ∉ exceptional index) ∧
      ∀ points : OrderedDistinctPoints count, (∀ index, points ∉ exceptional index) →
        ∀ degree : ℕ, 1 ≤ degree →
        ∀ polynomial : MvPolynomial (Fin 3) ℂ,
          polynomial ≠ 0 → polynomial.IsHomogeneous degree →
        ∀ multiplicities : Fin count → ℕ,
          (∀ index, multiplicityAtLeast polynomial (points.val index) (multiplicities index)) →
          (∑ index, (multiplicities index : ℝ)) < (degree : ℝ) * Real.sqrt (count : ℝ)

end Nagata

end

end OAI


