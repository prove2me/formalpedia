-- Prove2me | Definitions.hex_70.hex_4c.Def_STOC2027BoolCSP_Approximation_WSC_Tilt
-- name    : STOC2027BoolCSP_Approximation_WSC_Tilt
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:52.758349+00:00
-- url     : https://prove2.me/theorems/704c05bc-c0df-44f2-ba39-8c1e76e7a1fb
-- title:
--   Truncated Gaussian tilts and the adaptive orthant potential (port of Mulgund's Lean formalization)
-- statement:
--   A ported library (namespace `WeakSimplex`) of truncated exponential tilts and the adaptive variational potential used to bound Gaussian orthant probabilities.
--
--   With $\phi,\Phi$ the standard normal density and distribution function, it studies the inverse Mills ratio and its companion
--   $$r(s)=\frac{\phi(s)}{\Phi(s)},\qquad H(s)=s+r(s),\qquad \ell(s)=\log\Phi(s)+\frac{r(s)^2}{2},$$
--   the centered truncated tilt $x\mapsto e^{r(s)x}\mathbf 1[x\le H(s)]$ (whose first Gaussian moment vanishes), and the adaptive potential
--   $$\Psi_c(s)=\sum_{i=1}^m \ell(s_i)-\tfrac12\,(H(s)-c\mathbf 1)^{\mathsf T}R^{-1}(H(s)-c\mathbf 1).$$
--   Main results:
--
--   1. Derivatives and positivity of $r$, $H$ and $\ell$; $H$ is positive and strictly increasing; Mills-ratio bounds; truncated Gaussian moments.
--   2. For positive-definite $R$, $\Psi_c$ attains its maximum; at a maximizer the stationarity equation $s+a-Ra=c\mathbf 1$ with $a_i=r(s_i)$ holds, and the maximal value equals $\sum_i\log\Phi(s_i)+\tfrac12(\|a\|^2-a^{\mathsf T}Ra)$.
--   3. The Gaussian change-of-measure identity rewriting $\Pr(X\le c\mathbf 1)$, $X\sim N(0,R)$, as $e^{-a^{\mathsf T}Ra/2}\,\mathbb E\prod_i e^{a_iX_i}\mathbf 1[X_i\le H(s_i)]$, and the resulting lower-orthant comparison $\Pr(X\le c\mathbf 1)\ge\Phi(c)^m$ when $R\succeq J/m$ is positive definite.
--
--   Taking $c=0$ these are exactly the objects of Bakshi's variational bound (Proposition 4.2 of the mission source), after the change of variables $b=H(s)$.
--
--   **Formalization Note** Port of Mulgund's MIT-licensed Lean formalization to Lean 4.33.1 / Mathlib `0df444a`; it imports the companion library `STOC2027BoolCSP_Approximation_WSC_Product`. Modules are concatenated in dependency order; duplicated private helper names are suffixed with their module name.
-- source:
--   Mulgund, arXiv:2607.14087v4, Sections 3 and 5 (Lemma 5.1, Lemma 5.2, Theorem 5.4, equations (31)-(50)), pp. 9-18; Lean code ported from the MIT-licensed repository https://github.com/abhmul/weak-simplex-conjecture-lean (Copyright (c) 2026 Abhijeet Mulgund)

import Mathlib
import Definitions.hex_9f.hex_cc.Def_STOC2027BoolCSP_Approximation_WSC_Product

/-! Ported from the MIT-licensed Lean formalization of A. Mulgund,
`weak-simplex-conjecture-lean` (https://github.com/abhmul/weak-simplex-conjecture-lean),
Copyright (c) 2026 Abhijeet Mulgund, adapted to Lean 4.33.1 / Mathlib 0df444a. -/

-- ===== module Solutions.WSC.Vendor.StatLean.GaussianMGFShift =====
section

/-!
Vendored from StatLean commit `31c61ed887bf3be0def314a3b3e5375d203b5ba1`, original path
`StatLean/AsymptoticStatistics/ForMathlib/GaussianMGF.lean`, lines 396--618
(Apache-2.0).

Changes are limited to direct-import replacement, this attribution block, imports of
the two selected local StatLean providers, outer `WeakSimplex.Vendor.StatLean` namespace isolation,
and changing one prose-comment placeholder-scanner token to `have`. The four declaration
statements and proof bodies match the selected upstream slice.
-/

namespace WeakSimplex.Vendor.StatLean

open _root_.MeasureTheory _root_.ProbabilityTheory Matrix
open WeakSimplex.Vendor.StatLean.MeasureTheory
open scoped RealInnerProductSpace MatrixOrder ENNReal

namespace ProbabilityTheory

/-- **Girsanov / Esscher identity for 1D standard Gaussian**. Tilting
`gaussianReal 0 1` by the exponential density `exp(a · x - a² / 2)` produces
`gaussianReal a 1` — i.e., shifts the mean by `a`.

Proof by PDF comparison: both sides rewrite to `volume.withDensity f` via
`gaussianReal_of_var_ne_zero`, then `withDensity_mul` composes the 0-mean PDF
with the exponential tilt, and the resulting density matches the `a`-mean PDF
because `exp(-(x-a)²/2) = exp(-x²/2) · exp(a·x - a²/2)`.

First step of the Girsanov chain for the Theorem 7.10 `hTilt` provider; lifts
to the multivariate case via the product-measure representation of `stdGaussian`. -/
lemma gaussianReal_withDensity_exp_shift (a : ℝ) :
    (gaussianReal 0 1).withDensity
        (fun x => ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2)))
      = gaussianReal a 1 := by
  -- Both `gaussianReal`s have an explicit `volume.withDensity gaussianPDF` form
  -- (since `v = 1 ≠ 0`), turning the identity into a density-side comparison.
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0),
    gaussianReal_of_var_ne_zero a (by norm_num : (1 : NNReal) ≠ 0)]
  have h_tilt_meas :
      Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2))) := by
    fun_prop
  rw [← MeasureTheory.withDensity_mul volume (measurable_gaussianPDF 0 1) h_tilt_meas]
  congr 1
  ext x
  -- Pointwise identity on densities. Move ENNReal.ofReal out and reduce to real algebra.
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  congr 1
  -- Real identity: `gaussianPDFReal 0 1 x · exp(a·x - a²/2) = gaussianPDFReal a 1 x`.
  -- Expand the PDFs and collapse `exp(-x²/2) · exp(a·x - a²/2) = exp(-(x-a)²/2)`.
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Pi-product Girsanov for standard 1D Gaussians**. Tilting the product of `ι`
copies of `gaussianReal 0 1` by `exp(∑ᵢ aᵢ yᵢ - ∑ᵢ aᵢ² / 2)` shifts the mean in each
coordinate:
```
(Measure.pi (fun _ => gaussianReal 0 1)).withDensity
    (fun y => ENNReal.ofReal (Real.exp (∑ i, a i * y i - ∑ i, a i ^ 2 / 2)))
  = Measure.pi (fun i => gaussianReal (a i) 1).
```

Proof goes through `pi_withDensity_prod`: the exponential density factors as a
product `∏ i, exp(aᵢ yᵢ - aᵢ² / 2)`, each factor is the 1D Girsanov density, and
`gaussianReal_withDensity_exp_shift` shifts each component individually.

Second step of the multivariate Girsanov chain (`hTilt` for Theorem 7.10). -/
lemma pi_gaussianReal_withDensity_exp_shift {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).withDensity
        (fun y => ENNReal.ofReal (Real.exp (∑ i, a i * y i - ∑ i, a i ^ 2 / 2)))
      = Measure.pi (fun i : ι => gaussianReal (a i) 1) := by
  classical
  -- Record the 1D Girsanov identity on each coordinate; this gives the
  -- `IsProbabilityMeasure` instance needed for `pi_withDensity_prod`.
  have h1d : ∀ i, (gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (Real.exp (a i * x - a i ^ 2 / 2)))
        = gaussianReal (a i) 1 := fun i => gaussianReal_withDensity_exp_shift (a i)
  haveI : ∀ i, IsProbabilityMeasure ((gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (Real.exp (a i * x - a i ^ 2 / 2)))) := by
    intro i; rw [h1d i]; infer_instance
  -- Factor the product density: `exp(∑ aᵢyᵢ - ∑ aᵢ²/2) = ∏ exp(aᵢyᵢ - aᵢ²/2)`.
  have h_density : (fun y : ι → ℝ =>
        ENNReal.ofReal (Real.exp (∑ i, a i * y i - ∑ i, a i ^ 2 / 2)))
      = fun y => ∏ i, ENNReal.ofReal (Real.exp (a i * y i - a i ^ 2 / 2)) := by
    funext y
    rw [show (∑ i, a i * y i - ∑ i, a i ^ 2 / 2)
          = ∑ i, (a i * y i - a i ^ 2 / 2) from (Finset.sum_sub_distrib _ _).symm,
      Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
        (fun i _ => Real.exp_nonneg _)]
  rw [h_density, pi_withDensity_prod
    (f := fun i x => ENNReal.ofReal (Real.exp (a i * x - a i ^ 2 / 2)))
    (fun i => by fun_prop)]
  congr 1
  funext i
  exact h1d i

/-- **Standard Gaussian Girsanov on `EuclideanSpace ℝ ι`** (Esscher shift). Tilting
the standard Gaussian by `exp(⟪a, y⟫ - ‖a‖² / 2)` shifts the mean by `a`:
```
(stdGaussian (EuclideanSpace ℝ ι)).withDensity
    (fun y => ENNReal.ofReal (Real.exp (⟪a, y⟫ - ‖a‖² / 2)))
  = (stdGaussian (EuclideanSpace ℝ ι)).map (fun y => y + a).
```

Lifts the pi-version `pi_gaussianReal_withDensity_exp_shift` through the isomorphism
`(Measure.pi …).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι)` on both
sides. The LHS commutes withDensity past map (`withDensity_map_eq_map_withDensity`)
and expands `⟪a, toLp y⟫` / `‖a‖²` into coordinate sums. The RHS composes the maps
(`Measure.map_map`), rewrites `+ a` on the Lp side as `+ a.ofLp` on the pi side
(linearity of `WithLp.toLp`), and distributes via `pi_map_pi` + `gaussianReal_map_add_const`. -/
theorem stdGaussian_withDensity_exp_shift {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).withDensity
        (fun y => ENNReal.ofReal (Real.exp (⟪a, y⟫ - ‖a‖ ^ 2 / 2)))
      = (stdGaussian (EuclideanSpace ℝ ι)).map (fun y => y + a) := by
  classical
  -- Each 1D shift is a probability measure; promote for `pi_map_pi`'s SigmaFinite instance.
  haveI : ∀ i,
      IsProbabilityMeasure ((gaussianReal 0 1).map (fun x : ℝ => x + a.ofLp i)) := by
    intro i; rw [gaussianReal_map_add_const]; infer_instance
  -- Pull both sides back to `pi` via `map_pi_eq_stdGaussian`.
  rw [← map_pi_eq_stdGaussian (ι := ι)]
  -- LHS: commute withDensity past map. RHS: compose the two maps.
  rw [AsymptoticStatistics.Measure.withDensity_map_eq_map_withDensity _ _
    (by fun_prop) _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  -- Rewrite RHS function `(· + a) ∘ toLp = toLp ∘ (· + a.ofLp)` by linearity of `toLp`,
  -- then split the composed map back so both sides have `.map (toLp)` outermost.
  have h_add : ((fun y : EuclideanSpace ℝ ι => y + a) ∘ WithLp.toLp 2 (V := ι → ℝ))
      = (WithLp.toLp 2) ∘ fun y : ι → ℝ => y + a.ofLp := by
    funext y
    simp only [Function.comp_apply]
    rw [WithLp.toLp_add, WithLp.toLp_ofLp]
  rw [h_add, ← Measure.map_map (by fun_prop) (by fun_prop)]
  -- Strip the common `.map (toLp 2)` from both sides.
  congr 1
  -- LHS: rewrite the pulled-back density in pi-coord form, then apply pi-Girsanov.
  have h_density : ((fun y : EuclideanSpace ℝ ι =>
        ENNReal.ofReal (Real.exp (⟪a, y⟫ - ‖a‖ ^ 2 / 2))) ∘ WithLp.toLp 2 (V := ι → ℝ))
      = fun y : ι → ℝ =>
          ENNReal.ofReal (Real.exp (∑ i, a.ofLp i * y i - ∑ i, a.ofLp i ^ 2 / 2)) := by
    funext y
    simp only [Function.comp_apply]
    have h_inner : ⟪a, (WithLp.toLp 2 y : EuclideanSpace ℝ ι)⟫
        = ∑ i, a.ofLp i * y i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change y i * a.ofLp i = a.ofLp i * y i
      ring
    have h_norm : (‖a‖ : ℝ) ^ 2 / 2 = (∑ i, a.ofLp i ^ 2) / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [h_inner, h_norm, Finset.sum_div]
  rw [h_density, pi_gaussianReal_withDensity_exp_shift (fun i => a.ofLp i)]
  -- RHS: distribute the coordinate-wise shift through `pi_map_pi`.
  rw [show (fun y : ι → ℝ => y + a.ofLp) = (fun y i => y i + a.ofLp i) from rfl,
    Measure.pi_map_pi (fun i =>
      (by fun_prop : Measurable (fun x : ℝ => x + a.ofLp i)).aemeasurable)]
  simp_rw [gaussianReal_map_add_const, zero_add]

/-- **Multivariate Gaussian Girsanov / Esscher identity**. Tilting the centred
multivariate Gaussian `N(0, S)` by `exp(⟪h, y⟫ - ⟨h, S h⟩ / 2)` shifts the mean to
`S h`:
```
(multivariateGaussian 0 S).withDensity
    (fun y => ENNReal.ofReal (Real.exp (⟪h, y⟫ - (h.ofLp ⬝ᵥ S.mulVec h.ofLp) / 2)))
  = multivariateGaussian (toEuclideanCLM S h) S.
```

Lifts the `stdGaussian` version `stdGaussian_withDensity_exp_shift` through the
square-root decomposition `multivariateGaussian μ S = stdGaussian.map (μ + √S ·)`.

Let `A = toEuclideanCLM (sqrt S)`; by CFC, `A ∘ A = toEuclideanCLM S`, and since
`sqrt S ≥ 0`, `A` is self-adjoint. The LHS density composed with `A` simplifies:
`⟪h, A x⟫ = ⟪A h, x⟫` (self-adjoint) and `⟨h, S h⟩ = ‖A h‖²` (`A ∘ A = S`),
so `(tilt h) ∘ A = tilt_std (A h)`. Applying the `stdGaussian` shift at parameter
`A h` produces `stdGaussian.map (· + A h)`, and composing with `A` on the outside
yields `stdGaussian.map (fun x => A x + A (A h)) = stdGaussian.map (fun x =>
toEuclideanCLM S h + A x)`, which is `multivariateGaussian (toEuclideanCLM S h) S`
by definition. -/
theorem multivariateGaussian_withDensity_exp_shift {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (h : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 S).withDensity
        (fun y => ENNReal.ofReal (Real.exp (⟪h, y⟫
          - (h.ofLp ⬝ᵥ S.mulVec h.ofLp) / 2)))
      = multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) S h) S := by
  classical
  -- Abbreviation `A := toEuclideanCLM (sqrt S)` : self-adjoint, `A ∘ A = toEuclideanCLM S`.
  set A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) with hA_def
  set_option backward.isDefEq.respectTransparency false in
  have hA_sa : IsSelfAdjoint A :=
    (CFC.sqrt_nonneg S).isSelfAdjoint.map (toEuclideanCLM (𝕜 := ℝ))
  have hAA : A ∘L A = toEuclideanCLM (𝕜 := ℝ) S := by
    change A * A = toEuclideanCLM (𝕜 := ℝ) S
    rw [hA_def, ← map_mul, CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  have hA_meas : Measurable A := A.continuous.measurable
  -- Adjoint-swap helper.
  have h_inner_swap : ∀ u v, ⟪u, A v⟫ = ⟪A u, v⟫ := fun u v => by
    have := ContinuousLinearMap.adjoint_inner_left A v u
    rw [hA_sa.adjoint_eq] at this
    exact this.symm
  -- `A (A h) = toEuclideanCLM S h` from `A ∘L A = toEuclideanCLM S`.
  have hAAh : A (A h) = (toEuclideanCLM (𝕜 := ℝ) S) h := by
    change (A ∘L A) h = _
    rw [hAA]
  -- Unfold `multivariateGaussian 0 S = stdGaussian.map A` (the `0 +` simplifies).
  have hMvG0 : multivariateGaussian (0 : EuclideanSpace ℝ ι) S
      = (stdGaussian (EuclideanSpace ℝ ι)).map A := by
    rw [multivariateGaussian]
    congr 1
    funext x
    simp [hA_def]
  -- Unfold RHS similarly.
  have hMvGSh : multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) S h) S
      = (stdGaussian (EuclideanSpace ℝ ι)).map
          (fun x => toEuclideanCLM (𝕜 := ℝ) S h + A x) := by
    rw [multivariateGaussian]
  rw [hMvG0, hMvGSh]
  -- Commute withDensity past `.map A` on the LHS.
  rw [AsymptoticStatistics.Measure.withDensity_map_eq_map_withDensity _ _ hA_meas _
    (by fun_prop)]
  -- Rewrite the pulled-back density as the stdGaussian-tilt at parameter `A h`.
  have h_density : ((fun y : EuclideanSpace ℝ ι =>
        ENNReal.ofReal (Real.exp (⟪h, y⟫ - (h.ofLp ⬝ᵥ S.mulVec h.ofLp) / 2))) ∘ A)
      = fun x => ENNReal.ofReal (Real.exp (⟪A h, x⟫ - ‖A h‖ ^ 2 / 2)) := by
    funext x
    simp only [Function.comp_apply]
    -- Inner-product swap: `⟪h, A x⟫ = ⟪A h, x⟫`.
    have h_inner : ⟪h, A x⟫ = ⟪A h, x⟫ := h_inner_swap h x
    -- `‖A h‖² = h.ofLp ⬝ᵥ S.mulVec h.ofLp`.
    have h_norm_sq : ‖A h‖ ^ 2 = h.ofLp ⬝ᵥ S.mulVec h.ofLp := by
      rw [sq, ← real_inner_self_eq_norm_mul_norm, h_inner_swap, hAAh,
        real_inner_comm, Matrix.inner_toEuclideanCLM]
    rw [h_inner, h_norm_sq]
  rw [h_density, stdGaussian_withDensity_exp_shift (A h),
    Measure.map_map hA_meas (by fun_prop)]
  -- Collapse `A ∘ (· + A h) = (toEuclideanCLM S h + ·) ∘ A`.
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [A.map_add, hAAh, add_comm]

end ProbabilityTheory

end WeakSimplex.Vendor.StatLean


end


-- ===== module Solutions.WSC.Gaussian.Shift =====
section

/-!
# Gaussian exponential shift

This module wraps the selected StatLean Gaussian Esscher identity in project coordinates and
derives the corresponding lintegral change-of-measure formula.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace WeakSimplex

/-- Exponential tilting shifts a one-dimensional standard Gaussian by the tilt parameter. -/
theorem gaussianReal_withDensity_exp_shift (a : ℝ) :
    (gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2))) =
      gaussianReal a 1 :=
  Vendor.StatLean.ProbabilityTheory.gaussianReal_withDensity_exp_shift a

/-- Exponential tilting shifts a centered multivariate Gaussian by `R a`. -/
theorem multivariateGaussian_withDensity_exp_shift
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosSemidef) (a : Coord m) :
    (multivariateGaussian 0 R).withDensity
        (fun x ↦ ENNReal.ofReal
          (Real.exp (⟪a, x⟫_ℝ - qform R a / 2))) =
      multivariateGaussian (matrixMul R a) R := by
  simpa only [qform_eq_dotProduct, Coord.toFun, matrixMul] using
    Vendor.StatLean.ProbabilityTheory.multivariateGaussian_withDensity_exp_shift hR a

private theorem multivariateGaussian_eq_map_add
    {m : ℕ} (mu : Coord m) (R : Matrix (Fin m) (Fin m) ℝ) :
    multivariateGaussian mu R =
      Measure.map (fun x : Coord m ↦ x + mu) (multivariateGaussian 0 R) := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map]
  · congr 1
    funext x
    simp only [Function.comp_apply, zero_add, add_comm]
  all_goals fun_prop

/-- Lintegral form of the multivariate Gaussian exponential-shift identity. -/
theorem integral_exp_inner_sub_quadratic_mul
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosSemidef) (a : Coord m)
    {F : Coord m → ℝ} (hF : Measurable F) :
    (∫⁻ x, ENNReal.ofReal
        (Real.exp (⟪a, x⟫_ℝ - qform R a / 2) * F x)
      ∂multivariateGaussian 0 R) =
      ∫⁻ x, ENNReal.ofReal (F (x + matrixMul R a))
        ∂multivariateGaussian 0 R := by
  let rho : Coord m → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (⟪a, x⟫_ℝ - qform R a / 2))
  have hrho : Measurable rho := by
    dsimp only [rho]
    fun_prop
  have hF' : Measurable (fun x ↦ ENNReal.ofReal (F x)) := by
    fun_prop
  calc
    (∫⁻ x, ENNReal.ofReal
          (Real.exp (⟪a, x⟫_ℝ - qform R a / 2) * F x)
        ∂multivariateGaussian 0 R) =
        ∫⁻ x, rho x * ENNReal.ofReal (F x)
          ∂multivariateGaussian 0 R := by
      congr 1
      funext x
      exact ENNReal.ofReal_mul (Real.exp_nonneg _)
    _ = ∫⁻ x, ENNReal.ofReal (F x)
          ∂(multivariateGaussian 0 R).withDensity rho := by
      exact (lintegral_withDensity_eq_lintegral_mul
        (multivariateGaussian 0 R) hrho hF').symm
    _ = ∫⁻ x, ENNReal.ofReal (F x)
          ∂multivariateGaussian (matrixMul R a) R := by
      rw [show (multivariateGaussian 0 R).withDensity rho =
          multivariateGaussian (matrixMul R a) R by
        simpa only [rho] using multivariateGaussian_withDensity_exp_shift hR a]
    _ = ∫⁻ x, ENNReal.ofReal (F (x + matrixMul R a))
          ∂multivariateGaussian 0 R := by
      rw [multivariateGaussian_eq_map_add]
      exact lintegral_map hF' (by fun_prop)

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Normal.PDFCDF =====
section

namespace WeakSimplex

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

def normalPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

def normalCDF (x : ℝ) : ℝ := ∫ t in Set.Iic x, normalPDF t

private lemma continuous_normalPDF : Continuous normalPDF := by
  unfold normalPDF gaussianPDFReal
  fun_prop

private lemma integrable_normalPDF_PDFCDF : Integrable normalPDF := by
  exact integrable_gaussianPDFReal 0 1

lemma normalPDF_pos (x : ℝ) : 0 < normalPDF x := by
  exact gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma normalPDF_nonneg (x : ℝ) : 0 ≤ normalPDF x := (normalPDF_pos x).le

private lemma normalCDF_nonneg (x : ℝ) : 0 ≤ normalCDF x := by
  exact integral_nonneg_of_ae (ae_of_all _ fun y ↦ normalPDF_nonneg y)

lemma hasDerivAt_normalPDF (x : ℝ) :
    HasDerivAt normalPDF (-x * normalPDF x) x := by
  have hpdf : normalPDF =
      fun y : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by
    funext y
    norm_num [normalPDF, gaussianPDFReal]
  rw [hpdf]
  have hexp : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-x) x := by
    refine ((((hasDerivAt_id x).pow 2).neg.div_const 2).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      ring
    · exact Filter.Eventually.of_forall fun y ↦ by
        change -(y ^ 2) / 2 = -(y ^ 2) / 2
        rfl
  refine (((Real.hasDerivAt_exp _).comp x hexp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_
  ring

lemma normalCDF_eq_measure_Iic (x : ℝ) :
    ENNReal.ofReal (normalCDF x) = (gaussianReal 0 1) (Set.Iic x) := by
  exact (gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic x)).symm

lemma normalCDF_pos (x : ℝ) : 0 < normalCDF x := by
  rw [normalCDF, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y ↦ normalPDF_nonneg y) integrable_normalPDF_PDFCDF.integrableOn]
  have hsupp : Function.support normalPDF = Set.univ := by
    ext y
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    exact (normalPDF_pos y).ne'
  rw [hsupp, Set.univ_inter, Real.volume_Iic]
  simp

lemma normalCDF_lt_one (x : ℝ) : normalCDF x < 1 := by
  have htail : 0 < ∫ y in Set.Ioi x, normalPDF y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun y ↦ normalPDF_nonneg y) integrable_normalPDF_PDFCDF.integrableOn]
    have hsupp : Function.support normalPDF = Set.univ := by
      ext y
      simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
      exact (normalPDF_pos y).ne'
    rw [hsupp, Set.univ_inter, Real.volume_Ioi]
    simp
  have hsum : normalCDF x + ∫ y in Set.Ioi x, normalPDF y = 1 := by
    rw [normalCDF, intervalIntegral.integral_Iic_add_Ioi
      integrable_normalPDF_PDFCDF.integrableOn integrable_normalPDF_PDFCDF.integrableOn]
    exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  linarith

lemma hasDerivAt_normalCDF (x : ℝ) : HasDerivAt normalCDF (normalPDF x) x := by
  have hFTC : HasDerivAt (fun u ↦ ∫ y in x..u, normalPDF y) (normalPDF x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_normalPDF.intervalIntegrable x x)
      continuous_normalPDF.aestronglyMeasurable.stronglyMeasurableAtFilter
      continuous_normalPDF.continuousAt
  let C := ∫ y in Set.Iic x, normalPDF y
  have hEq : normalCDF = fun u ↦ C + ∫ y in x..u, normalPDF y := by
    funext u
    rw [normalCDF]
    change (∫ y in Set.Iic u, normalPDF y) = (∫ y in Set.Iic x, normalPDF y) + _
    have h := intervalIntegral.integral_Iic_sub_Iic
      (a := x) (b := u) integrable_normalPDF_PDFCDF.integrableOn
      integrable_normalPDF_PDFCDF.integrableOn
    linarith
  rw [hEq]
  change HasDerivAt
    ((fun _ : ℝ ↦ C) + fun u ↦ ∫ y in x..u, normalPDF y) (normalPDF x) x
  simpa only [zero_add] using (hasDerivAt_const x C).add hFTC

private lemma normalCDF_eq_cdf (x : ℝ) : normalCDF x = cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]
  exact (ENNReal.toReal_ofReal (normalCDF_nonneg x)).symm

lemma tendsto_normalCDF_atTop : Tendsto normalCDF atTop (𝓝 1) := by
  have hfun : normalCDF = cdf (gaussianReal 0 1) := funext normalCDF_eq_cdf
  rw [hfun]
  exact tendsto_cdf_atTop (gaussianReal 0 1)

lemma tendsto_normalCDF_atBot : Tendsto normalCDF atBot (𝓝 0) := by
  have hfun : normalCDF = cdf (gaussianReal 0 1) := funext normalCDF_eq_cdf
  rw [hfun]
  exact tendsto_cdf_atBot (gaussianReal 0 1)

end

end WeakSimplex


end


-- ===== module Solutions.WSC.Normal.TruncatedMoments =====
section

namespace WeakSimplex

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private lemma integrable_mul_normalPDF_TruncatedMoments :
    Integrable (fun x : ℝ ↦ x * normalPDF x) := by
  have hgauss : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hgauss
  simpa [normalPDF] using hgauss

private lemma integrable_sq_mul_normalPDF_TruncatedMoments :
    Integrable (fun x : ℝ ↦ x ^ 2 * normalPDF x) := by
  have hgauss : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa only [id_eq] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hgauss
  simpa [normalPDF] using hgauss

private lemma integrable_normalPDF_TruncatedMoments : Integrable normalPDF := by
  exact integrable_gaussianPDFReal 0 1

private lemma tendsto_normalPDF_atBot_TruncatedMoments : Tendsto normalPDF atBot (𝓝 0) := by
  apply tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (f' := fun x : ℝ ↦ -(x * normalPDF x))
  · intro x _
    refine (hasDerivAt_normalPDF x).congr_deriv ?_
    ring
  · exact integrable_mul_normalPDF_TruncatedMoments.neg.integrableOn
  · exact integrable_normalPDF_TruncatedMoments.integrableOn

private lemma hasDerivAt_mul_normalPDF (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * normalPDF y)
      (normalPDF x - x ^ 2 * normalPDF x) x := by
  refine ((hasDerivAt_id x).mul (hasDerivAt_normalPDF x)).congr_deriv ?_
  simp only [id_eq]
  ring

private lemma integrable_deriv_mul_normalPDF :
    Integrable (fun x : ℝ ↦ normalPDF x - x ^ 2 * normalPDF x) :=
  integrable_normalPDF_TruncatedMoments.sub integrable_sq_mul_normalPDF_TruncatedMoments

private lemma tendsto_mul_normalPDF_atBot :
    Tendsto (fun x : ℝ ↦ x * normalPDF x) atBot (𝓝 0) := by
  apply tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (f' := fun x : ℝ ↦ normalPDF x - x ^ 2 * normalPDF x)
  · exact fun x _ ↦ hasDerivAt_mul_normalPDF x
  · exact integrable_deriv_mul_normalPDF.integrableOn
  · exact integrable_mul_normalPDF_TruncatedMoments.integrableOn

lemma truncated_first_moment (s : ℝ) :
    ∫ x in Set.Iic s, x * normalPDF x = -normalPDF s := by
  have hderiv : ∀ x ∈ Set.Iic s,
      HasDerivAt (fun y : ℝ ↦ -normalPDF y) (x * normalPDF x) x := by
    intro x _
    refine (hasDerivAt_normalPDF x).neg.congr_deriv ?_
    ring
  have hlim : Tendsto (fun x : ℝ ↦ -normalPDF x) atBot (𝓝 0) := by
    simpa only [neg_zero] using tendsto_normalPDF_atBot_TruncatedMoments.neg
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    integrable_mul_normalPDF_TruncatedMoments.integrableOn hlim

private lemma hasDerivAt_second_antiderivative (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ normalCDF y - y * normalPDF y)
      (x ^ 2 * normalPDF x) x := by
  refine ((hasDerivAt_normalCDF x).sub (hasDerivAt_mul_normalPDF x)).congr_deriv ?_
  ring

private lemma tendsto_second_antiderivative_atBot :
    Tendsto (fun x : ℝ ↦ normalCDF x - x * normalPDF x) atBot (𝓝 0) := by
  simpa only [sub_zero] using tendsto_normalCDF_atBot.sub tendsto_mul_normalPDF_atBot

lemma truncated_second_moment (s : ℝ) :
    ∫ x in Set.Iic s, x ^ 2 * normalPDF x = normalCDF s - s * normalPDF s := by
  have hderiv : ∀ x ∈ Set.Iic s,
      HasDerivAt (fun y : ℝ ↦ normalCDF y - y * normalPDF y)
        (x ^ 2 * normalPDF x) x := by
    exact fun x _ ↦ hasDerivAt_second_antiderivative x
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    integrable_sq_mul_normalPDF_TruncatedMoments.integrableOn tendsto_second_antiderivative_atBot

end

end WeakSimplex


end


-- ===== module Solutions.WSC.Normal.Mills =====
section

/-!
# Mills bounds for the standard normal distribution

This module proves the upper and lower one-sided Mills estimates needed for the scalar tilt
endpoints.
-/

namespace WeakSimplex

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private lemma normalPDF_neg_Mills (x : ℝ) : normalPDF (-x) = normalPDF x := by
  simp only [normalPDF, gaussianPDFReal]
  congr 2
  ring

private lemma integrable_normalPDF_Mills : Integrable normalPDF := by
  exact integrable_gaussianPDFReal 0 1

private lemma integrable_mul_normalPDF_Mills :
    Integrable (fun x : ℝ ↦ x * normalPDF x) := by
  have hgauss : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hgauss
  simpa [normalPDF] using hgauss

private lemma tendsto_normalPDF_atBot_Mills : Tendsto normalPDF atBot (𝓝 0) := by
  apply tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (f' := fun x : ℝ ↦ -(x * normalPDF x))
  · intro x _
    refine (hasDerivAt_normalPDF x).congr_deriv ?_
    ring
  · exact integrable_mul_normalPDF_Mills.neg.integrableOn
  · exact integrable_normalPDF_Mills.integrableOn

private lemma integrable_div_sq_normalPDF_Iic (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ normalPDF x / x ^ 2) (Set.Iic (-t)) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ (1 / t ^ 2) * normalPDF x) (Set.Iic (-t)) :=
    (integrable_normalPDF_Mills.const_mul (1 / t ^ 2)).integrableOn
  change Integrable _ (volume.restrict (Set.Iic (-t)))
  change Integrable _ (volume.restrict (Set.Iic (-t))) at hdom
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ normalPDF x / x ^ 2)
      (volume.restrict (Set.Iic (-t))) := by
    exact ((measurable_gaussianPDFReal 0 1).div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  refine hdom.mono hmeas ?_
  exact ae_restrict_of_forall_mem measurableSet_Iic fun x hx ↦ by
    change x ≤ -t at hx
    have hxt : t ≤ -x := by linarith
    have hsquare : t ^ 2 ≤ x ^ 2 := by nlinarith
    have hinv : 1 / x ^ 2 ≤ 1 / t ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos ht) hsquare
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (normalPDF_pos x).le (sq_nonneg x)),
      abs_of_nonneg (mul_nonneg (by positivity) (normalPDF_pos x).le)]
    calc
      normalPDF x / x ^ 2 = (1 / x ^ 2) * normalPDF x := by ring
      _ ≤ (1 / t ^ 2) * normalPDF x :=
        mul_le_mul_of_nonneg_right hinv (normalPDF_pos x).le

private lemma hasDerivAt_millsAntiderivative (t x : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Iic (-t)) :
    HasDerivAt (fun y : ℝ ↦ normalPDF y / (-y))
      (normalPDF x + normalPDF x / x ^ 2) x := by
  have hxneg : x < 0 := lt_of_le_of_lt hx (neg_neg_of_pos ht)
  have hx0 : x ≠ 0 := hxneg.ne
  refine ((hasDerivAt_normalPDF x).div (hasDerivAt_id x).neg (neg_ne_zero.mpr hx0)).congr_deriv ?_
  simp only [id_eq, Pi.neg_apply]
  field_simp [hx0]
  ring

private lemma mills_parts_identity (t : ℝ) (ht : 0 < t) :
    normalPDF t / t = normalCDF (-t) +
      ∫ x in Set.Iic (-t), normalPDF x / x ^ 2 := by
  have hdiv := integrable_div_sq_normalPDF_Iic t ht
  have hpdf : IntegrableOn normalPDF (Set.Iic (-t)) := integrable_normalPDF_Mills.integrableOn
  have hlim : Tendsto (fun x : ℝ ↦ normalPDF x / (-x)) atBot (𝓝 0) := by
    simpa only using tendsto_normalPDF_atBot_Mills.div_atTop tendsto_neg_atBot_atTop
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x hx ↦ hasDerivAt_millsAntiderivative t x ht hx) (hpdf.add hdiv) hlim
  rw [integral_add hpdf hdiv] at h
  simpa [normalCDF, normalPDF_neg_Mills] using h.symm

private lemma mills_remainder_le (t : ℝ) (ht : 0 < t) :
    (∫ x in Set.Iic (-t), normalPDF x / x ^ 2) ≤ normalCDF (-t) / t ^ 2 := by
  have hdiv := integrable_div_sq_normalPDF_Iic t ht
  have hdom : IntegrableOn (fun x : ℝ ↦ (1 / t ^ 2) * normalPDF x) (Set.Iic (-t)) :=
    (integrable_normalPDF_Mills.const_mul (1 / t ^ 2)).integrableOn
  have hmono : (∫ x in Set.Iic (-t), normalPDF x / x ^ 2) ≤
      ∫ x in Set.Iic (-t), (1 / t ^ 2) * normalPDF x := by
    refine integral_mono_ae hdiv hdom ?_
    exact ae_restrict_of_forall_mem measurableSet_Iic fun x hx ↦ by
      change x ≤ -t at hx
      have hxt : t ≤ -x := by linarith
      have hsquare : t ^ 2 ≤ x ^ 2 := by nlinarith
      have hinv : 1 / x ^ 2 ≤ 1 / t ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos ht) hsquare
      calc
        normalPDF x / x ^ 2 = (1 / x ^ 2) * normalPDF x := by ring
        _ ≤ (1 / t ^ 2) * normalPDF x :=
          mul_le_mul_of_nonneg_right hinv (normalPDF_pos x).le
  calc
    (∫ x in Set.Iic (-t), normalPDF x / x ^ 2) ≤
        ∫ x in Set.Iic (-t), (1 / t ^ 2) * normalPDF x := hmono
    _ = normalCDF (-t) / t ^ 2 := by
      rw [integral_const_mul]
      simp only [normalCDF]
      ring

lemma mills_upper (t : ℝ) (ht : 0 < t) :
    normalCDF (-t) ≤ normalPDF t / t := by
  have hpdf : IntegrableOn normalPDF (Set.Iic (-t)) := integrable_normalPDF_Mills.integrableOn
  have hright : IntegrableOn (fun x : ℝ ↦ (-x / t) * normalPDF x) (Set.Iic (-t)) := by
    have h := integrable_mul_normalPDF_Mills.const_mul (-1 / t)
    exact h.congr (ae_of_all _ fun x ↦ by ring) |>.integrableOn
  have hmono : (∫ x in Set.Iic (-t), normalPDF x) ≤
      ∫ x in Set.Iic (-t), (-x / t) * normalPDF x := by
    refine integral_mono_ae hpdf hright ?_
    exact ae_restrict_of_forall_mem measurableSet_Iic fun x hx ↦ by
      change x ≤ -t at hx
      have hratio : 1 ≤ -x / t := (le_div_iff₀ ht).2 (by linarith)
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hratio (normalPDF_pos x).le
  rw [← normalCDF] at hmono
  calc
    normalCDF (-t) ≤ ∫ x in Set.Iic (-t), (-x / t) * normalPDF x := hmono
    _ = (-1 / t) * ∫ x in Set.Iic (-t), x * normalPDF x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by ring
    _ = (-1 / t) * (-normalPDF (-t)) := by rw [truncated_first_moment]
    _ = normalPDF t / t := by rw [normalPDF_neg_Mills]; ring

lemma mills_lower (t : ℝ) (ht : 0 < t) :
    t / (1 + t ^ 2) * normalPDF t ≤ normalCDF (-t) := by
  have hparts := mills_parts_identity t ht
  have hrem := mills_remainder_le t ht
  have hmain : normalPDF t / t ≤ normalCDF (-t) + normalCDF (-t) / t ^ 2 := by
    linarith
  have hscaled := mul_le_mul_of_nonneg_right hmain (sq_nonneg t)
  have hleft : normalPDF t / t * t ^ 2 = t * normalPDF t := by
    field_simp [ht.ne']
  have hright :
      (normalCDF (-t) + normalCDF (-t) / t ^ 2) * t ^ 2 =
        normalCDF (-t) * (1 + t ^ 2) := by
    field_simp [ht.ne']
    ring
  have hscaled' : t * normalPDF t ≤ normalCDF (-t) * (1 + t ^ 2) := by
    rwa [hleft, hright] at hscaled
  rw [show t / (1 + t ^ 2) * normalPDF t =
    (t * normalPDF t) / (1 + t ^ 2) by ring]
  exact (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hscaled')

end

end WeakSimplex


end


-- ===== module Solutions.WSC.Normal.TiltFunctions =====
section

/-!
# Scalar tilt functions

This module proves the derivative, strict-positivity, sign, and endpoint properties of the scalar
tilt functions used by the adaptive potential.
-/

namespace WeakSimplex

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

def r (s : ℝ) : ℝ := normalPDF s / normalCDF s

def H (s : ℝ) : ℝ := s + r s

def localLogMass (s : ℝ) : ℝ :=
  Real.log (normalCDF s) + (r s) ^ 2 / 2

lemma r_pos (s : ℝ) : 0 < r s := by
  exact div_pos (normalPDF_pos s) (normalCDF_pos s)

lemma hasDerivAt_r (s : ℝ) :
    HasDerivAt r (-r s * H s) s := by
  unfold r
  refine ((hasDerivAt_normalPDF s).div (hasDerivAt_normalCDF s)
    (normalCDF_pos s).ne').congr_deriv ?_
  simp only [H, r]
  field_simp [(normalCDF_pos s).ne']
  ring

lemma hasDerivAt_H (s : ℝ) :
    HasDerivAt H (1 - s * r s - (r s) ^ 2) s := by
  unfold H
  refine ((hasDerivAt_id s).add (hasDerivAt_r s)).congr_deriv ?_
  simp only [H]
  ring

private lemma integrable_normalPDF_TiltFunctions : Integrable normalPDF := by
  exact integrable_gaussianPDFReal 0 1

private lemma integrable_mul_normalPDF_TiltFunctions :
    Integrable (fun x : ℝ ↦ x * normalPDF x) := by
  have hgauss : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hgauss
  simpa [normalPDF] using hgauss

private lemma integrable_sq_mul_normalPDF_TiltFunctions :
    Integrable (fun x : ℝ ↦ x ^ 2 * normalPDF x) := by
  have hgauss : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa only [id_eq] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hgauss
  simpa [normalPDF] using hgauss

private lemma integrable_centered_sq_normalPDF (s : ℝ) :
    Integrable (fun x : ℝ ↦ (x + r s) ^ 2 * normalPDF x) := by
  have hsum : Integrable (fun x : ℝ ↦ x ^ 2 * normalPDF x +
      (2 * r s) * (x * normalPDF x) + (r s) ^ 2 * normalPDF x) :=
    (integrable_sq_mul_normalPDF_TiltFunctions.add
      (integrable_mul_normalPDF_TiltFunctions.const_mul (2 * r s))).add
      (integrable_normalPDF_TiltFunctions.const_mul ((r s) ^ 2))
  exact hsum.congr (ae_of_all _ fun x ↦ by ring)

private lemma centered_sq_integral (s : ℝ) :
    (∫ x in Set.Iic s, (x + r s) ^ 2 * normalPDF x) =
      normalCDF s * (1 - s * r s - (r s) ^ 2) := by
  have hsq : IntegrableOn (fun x : ℝ ↦ x ^ 2 * normalPDF x) (Set.Iic s) :=
    integrable_sq_mul_normalPDF_TiltFunctions.integrableOn
  have hfirst : IntegrableOn (fun x : ℝ ↦ (2 * r s) * (x * normalPDF x))
      (Set.Iic s) := (integrable_mul_normalPDF_TiltFunctions.const_mul (2 * r s)).integrableOn
  have hzero : IntegrableOn (fun x : ℝ ↦ (r s) ^ 2 * normalPDF x) (Set.Iic s) :=
    (integrable_normalPDF_TiltFunctions.const_mul ((r s) ^ 2)).integrableOn
  calc
    (∫ x in Set.Iic s, (x + r s) ^ 2 * normalPDF x) =
        ∫ x in Set.Iic s, x ^ 2 * normalPDF x +
          (2 * r s) * (x * normalPDF x) + (r s) ^ 2 * normalPDF x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by ring
    _ = (∫ x in Set.Iic s, x ^ 2 * normalPDF x) +
        (∫ x in Set.Iic s, (2 * r s) * (x * normalPDF x)) +
        ∫ x in Set.Iic s, (r s) ^ 2 * normalPDF x := by
      calc
        (∫ x in Set.Iic s, x ^ 2 * normalPDF x +
            (2 * r s) * (x * normalPDF x) + (r s) ^ 2 * normalPDF x) =
            (∫ x in Set.Iic s, x ^ 2 * normalPDF x +
              (2 * r s) * (x * normalPDF x)) +
              ∫ x in Set.Iic s, (r s) ^ 2 * normalPDF x := by
          exact integral_add (hsq.add hfirst) hzero
        _ = (∫ x in Set.Iic s, x ^ 2 * normalPDF x) +
            (∫ x in Set.Iic s, (2 * r s) * (x * normalPDF x)) +
            ∫ x in Set.Iic s, (r s) ^ 2 * normalPDF x := by
          rw [integral_add hsq hfirst]
    _ = (normalCDF s - s * normalPDF s) +
        (2 * r s) * (-normalPDF s) + (r s) ^ 2 * normalCDF s := by
      rw [truncated_second_moment, integral_const_mul, truncated_first_moment,
        integral_const_mul]
      rfl
    _ = normalCDF s * (1 - s * r s - (r s) ^ 2) := by
      have hpdf : normalPDF s = r s * normalCDF s := by
        rw [r]
        field_simp [(normalCDF_pos s).ne']
      rw [hpdf]
      ring

private lemma centered_sq_integral_pos (s : ℝ) :
    0 < ∫ x in Set.Iic s, (x + r s) ^ 2 * normalPDF x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (normalPDF_pos x).le)
    (integrable_centered_sq_normalPDF s).integrableOn).2
  rw [show Function.support (fun x : ℝ ↦ (x + r s) ^ 2 * normalPDF x) =
      {x | x ≠ -r s} by
    ext x
    simp only [Function.mem_support, Set.mem_setOf_eq]
    constructor
    · intro h hx
      apply h
      rw [hx]
      norm_num
    · intro hx
      apply mul_ne_zero
      · apply pow_ne_zero
        intro h
        apply hx
        linarith
      · exact (normalPDF_pos x).ne']
  rw [show {x : ℝ | x ≠ -r s} ∩ Set.Iic s = Set.Iic s \ {-r s} by
    ext
    simp [and_comm]]
  rw [MeasureTheory.measure_sdiff_null ((Set.finite_singleton (-r s)).measure_zero volume),
    Real.volume_Iic]
  exact ENNReal.zero_lt_top

lemma H_deriv_pos (s : ℝ) :
    0 < 1 - s * r s - (r s) ^ 2 := by
  have hpos := centered_sq_integral_pos s
  rw [centered_sq_integral] at hpos
  nlinarith [normalCDF_pos s]

private lemma integrable_gap_mul_normalPDF (s : ℝ) :
    Integrable (fun x : ℝ ↦ (s - x) * normalPDF x) := by
  have hdiff : Integrable (fun x : ℝ ↦ s * normalPDF x - x * normalPDF x) :=
    (integrable_normalPDF_TiltFunctions.const_mul s).sub integrable_mul_normalPDF_TiltFunctions
  exact hdiff.congr (ae_of_all _ fun x ↦ by ring)

private lemma gap_integral_pos (s : ℝ) :
    0 < ∫ x in Set.Iic s, (s - x) * normalPDF x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Iic).mono fun x hx ↦
      mul_nonneg (sub_nonneg.mpr hx) (normalPDF_pos x).le)
    (integrable_gap_mul_normalPDF s).integrableOn).2
  rw [show Function.support (fun x : ℝ ↦ (s - x) * normalPDF x) =
      {x | x ≠ s} by
    ext x
    simp only [Function.mem_support, Set.mem_setOf_eq]
    constructor
    · intro h hx
      apply h
      rw [hx]
      norm_num
    · intro hx
      exact mul_ne_zero (sub_ne_zero.mpr hx.symm) (normalPDF_pos x).ne']
  rw [show {x : ℝ | x ≠ s} ∩ Set.Iic s = Set.Iio s by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨hx, hxs⟩
      exact lt_of_le_of_ne hxs hx
    · intro hxs
      exact ⟨hxs.ne, hxs.le⟩]
  rw [Real.volume_Iio]
  exact ENNReal.zero_lt_top

lemma H_pos (s : ℝ) : 0 < H s := by
  have hpos := gap_integral_pos s
  have hfirst : IntegrableOn (fun x : ℝ ↦ s * normalPDF x) (Set.Iic s) :=
    (integrable_normalPDF_TiltFunctions.const_mul s).integrableOn
  have hsecond : IntegrableOn (fun x : ℝ ↦ x * normalPDF x) (Set.Iic s) :=
    integrable_mul_normalPDF_TiltFunctions.integrableOn
  rw [show (fun x : ℝ ↦ (s - x) * normalPDF x) =
      fun x ↦ s * normalPDF x - x * normalPDF x by
    funext x
    ring,
    integral_sub hfirst hsecond, integral_const_mul, truncated_first_moment] at hpos
  change 0 < s * normalCDF s - -normalPDF s at hpos
  have hpdf : normalPDF s = r s * normalCDF s := by
    rw [r]
    field_simp [(normalCDF_pos s).ne']
  rw [hpdf] at hpos
  simp only [H]
  nlinarith [normalCDF_pos s]

lemma hasDerivAt_localLogMass (s : ℝ) :
    HasDerivAt localLogMass
      (r s * (1 - s * r s - (r s) ^ 2)) s := by
  unfold localLogMass
  refine (((hasDerivAt_normalCDF s).log (normalCDF_pos s).ne').add
    (((hasDerivAt_r s).pow 2).div_const 2)).congr_deriv ?_
  rw [show normalPDF s / normalCDF s = r s by rfl]
  simp only [H]
  ring

private lemma tendsto_normalPDF_atTop : Tendsto normalPDF atTop (𝓝 0) := by
  apply tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (f' := fun x : ℝ ↦ -(x * normalPDF x))
  · intro x _
    refine (hasDerivAt_normalPDF x).congr_deriv ?_
    ring
  · exact integrable_mul_normalPDF_TiltFunctions.neg.integrableOn
  · exact integrable_normalPDF_TiltFunctions.integrableOn

private lemma tendsto_r_atTop : Tendsto r atTop (𝓝 0) := by
  change Tendsto (normalPDF / normalCDF) atTop (𝓝 0)
  simpa only [zero_div] using
    tendsto_normalPDF_atTop.div tendsto_normalCDF_atTop one_ne_zero

lemma localLogMass_tendsto_atTop :
    Tendsto localLogMass atTop (𝓝 0) := by
  have hlog : Tendsto (fun s ↦ Real.log (normalCDF s)) atTop (𝓝 0) := by
    simpa only [Real.log_one] using tendsto_normalCDF_atTop.log one_ne_zero
  have hr : Tendsto (fun s ↦ (r s) ^ 2 / 2) atTop (𝓝 0) := by
    have h := (tendsto_r_atTop.pow 2).div_const 2
    norm_num at h
    exact h
  change Tendsto (fun s ↦ Real.log (normalCDF s) + (r s) ^ 2 / 2) atTop (𝓝 0)
  simpa only [zero_add] using hlog.add hr

lemma localLogMass_neg (s : ℝ) :
    localLogMass s < 0 := by
  have hstrict : StrictMono localLogMass := strictMono_of_hasDerivAt_pos
    hasDerivAt_localLogMass fun x ↦ mul_pos (r_pos x) (H_deriv_pos x)
  calc
    localLogMass s < localLogMass (s + 1) := hstrict (by linarith)
    _ ≤ 0 := hstrict.monotone.ge_of_tendsto localLogMass_tendsto_atTop (s + 1)

private lemma normalPDF_neg_TiltFunctions (x : ℝ) : normalPDF (-x) = normalPDF x := by
  simp only [normalPDF, gaussianPDFReal]
  congr 2
  ring

private lemma r_neg_le (t : ℝ) (ht : 0 < t) :
    r (-t) ≤ t + 1 / t := by
  have hfactor : 0 ≤ (1 + t ^ 2) / t := (div_nonneg (by positivity) ht.le)
  have h := mul_le_mul_of_nonneg_left (mills_lower t ht) hfactor
  have hleft : (1 + t ^ 2) / t *
      (t / (1 + t ^ 2) * normalPDF t) = normalPDF t := by
    field_simp [ht.ne']
  have hright : (1 + t ^ 2) / t * normalCDF (-t) =
      (t + 1 / t) * normalCDF (-t) := by
    field_simp [ht.ne']
    ring
  rw [hleft, hright] at h
  apply (div_le_iff₀ (normalCDF_pos (-t))).2
  simpa only [r, normalPDF_neg_TiltFunctions] using h

private lemma log_normalPDF_div (t : ℝ) (ht : 0 < t) :
    Real.log (normalPDF t / t) =
      -(t ^ 2) / 2 - Real.log t - Real.log (Real.sqrt (2 * Real.pi)) := by
  rw [show normalPDF t = (Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp (-(t ^ 2) / 2) by norm_num [normalPDF, gaussianPDFReal]]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)
  rw [Real.log_div (mul_ne_zero (inv_ne_zero hsqrt.ne') (Real.exp_ne_zero _)) ht.ne',
    Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_ne_zero _), Real.log_inv,
    Real.log_exp]
  ring

private lemma localLogMass_neg_le (t : ℝ) (ht : 0 < t) :
    localLogMass (-t) ≤
      1 + 1 / (2 * t ^ 2) - Real.log t - Real.log (Real.sqrt (2 * Real.pi)) := by
  have hlog : Real.log (normalCDF (-t)) ≤ Real.log (normalPDF t / t) :=
    Real.log_le_log (normalCDF_pos (-t)) (mills_upper t ht)
  have hrnonneg : 0 ≤ r (-t) := (r_pos (-t)).le
  have hboundnonneg : 0 ≤ t + 1 / t := add_nonneg ht.le (one_div_nonneg.mpr ht.le)
  have hrsq : (r (-t)) ^ 2 ≤ (t + 1 / t) ^ 2 :=
    (sq_le_sq₀ hrnonneg hboundnonneg).2 (r_neg_le t ht)
  calc
    localLogMass (-t) ≤
        Real.log (normalPDF t / t) + (t + 1 / t) ^ 2 / 2 := by
      exact add_le_add hlog (div_le_div_of_nonneg_right hrsq (by norm_num))
    _ = 1 + 1 / (2 * t ^ 2) - Real.log t -
        Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [log_normalPDF_div t ht]
      field_simp [ht.ne']
      ring

private lemma tendsto_millsEnvelope_atTop :
    Tendsto (fun t : ℝ ↦ 1 + 1 / (2 * t ^ 2) - Real.log t -
      Real.log (Real.sqrt (2 * Real.pi))) atTop atBot := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  have hinv : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hsmall : Tendsto (fun t : ℝ ↦ 1 / (2 * t ^ 2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_inv_rev, one_mul, zero_mul] using
      hinv.mul_const (1 / 2 : ℝ)
  have hfinite : Tendsto (fun t : ℝ ↦ 1 + 1 / (2 * t ^ 2) -
      Real.log (Real.sqrt (2 * Real.pi))) atTop
      (𝓝 (1 - Real.log (Real.sqrt (2 * Real.pi)))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hsmall).sub tendsto_const_nhds
  have hneglog : Tendsto (fun t : ℝ ↦ -Real.log t) atTop atBot :=
    tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop
  convert hfinite.add_atBot hneglog using 1
  funext t
  ring

private lemma tendsto_localLogMass_neg_atTop :
    Tendsto (fun t : ℝ ↦ localLogMass (-t)) atTop atBot := by
  apply tendsto_atBot.2
  intro b
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_millsEnvelope_atTop.eventually (eventually_le_atBot b)] with t ht hb
  exact (localLogMass_neg_le t ht).trans hb

lemma localLogMass_tendsto_atBot :
    Tendsto localLogMass atBot atBot := by
  have h := tendsto_localLogMass_neg_atTop.comp tendsto_neg_atBot_atTop
  change Tendsto (fun s : ℝ ↦ localLogMass (-(-s))) atBot atBot at h
  simpa only [neg_neg] using h

end

end WeakSimplex


end


-- ===== module Solutions.WSC.Tilt.RankOneInverse =====
section

/-!
# Rank-one inverse bound

This module proves the inverse quadratic bound forced by weak-simplex covariance domination. The
proof evaluates the semidefinite difference at the inverse image of the all-ones vector.
-/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace WeakSimplex

private theorem qform_sub
    {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (x : Coord m) :
    qform (A - B) x = qform A x - qform B x := by
  simp [qform, matrixMul, inner_sub_right]

private theorem qform_smul_matrix
    {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (x : Coord m) :
    qform (c • A) x = c * qform A x := by
  simp [qform, matrixMul, real_inner_smul_right]

private theorem qform_allOnesMatrix {m : ℕ} (x : Coord m) :
    qform (allOnesMatrix m) x = (∑ i, x i) ^ 2 := by
  rw [qform_eq_dotProduct]
  simp [allOnesMatrix, Matrix.mulVec, dotProduct, Coord.toFun, pow_two,
    Finset.sum_mul]

private theorem inner_allOnesVector {m : ℕ} (x : Coord m) :
    ⟪allOnesVector m, x⟫_ℝ = ∑ i, x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [allOnesVector, dotProduct]

private theorem allOnesVector_ne_zero {m : ℕ} (hm : 0 < m) :
    allOnesVector m ≠ 0 := by
  intro h
  let i : Fin m := ⟨0, hm⟩
  have hi := congrArg (fun x : Coord m ↦ x i) h
  change (1 : ℝ) = 0 at hi
  exact one_ne_zero hi

/-- The weak-simplex rank-one domination bounds the inverse quadratic form at the all-ones
vector. -/
theorem rankOne_inverse_bound
    {m : ℕ} (hm : 0 < m)
    {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef)
    (hdom : (R - (1 / (m : ℝ)) • allOnesMatrix m).PosSemidef) :
    qform R⁻¹ (allOnesVector m) ≤ (m : ℝ) := by
  classical
  let one : Coord m := allOnesVector m
  let x : Coord m := matrixMul R⁻¹ one
  let t : ℝ := qform R⁻¹ one
  have hone : one ≠ 0 := by
    simpa only [one] using allOnesVector_ne_zero hm
  have htpos : 0 < t := by
    exact qform_pos_of_posDef hR.inv hone
  have hRx : matrixMul R x = one := by
    exact matrixMul_inv_right hR one
  have hqRx : qform R x = t := by
    calc
      qform R x = ⟪x, matrixMul R x⟫_ℝ := rfl
      _ = ⟪x, one⟫_ℝ := by rw [hRx]
      _ = ⟪one, x⟫_ℝ := (real_inner_comm x one).symm
      _ = t := rfl
  have hsum : (∑ i, x i) = t := by
    calc
      (∑ i, x i) = ⟪one, x⟫_ℝ := by
        simpa only [one] using (inner_allOnesVector x).symm
      _ = t := rfl
  have hnonneg := qform_nonneg_of_posSemidef hdom x
  rw [qform_sub, qform_smul_matrix, hqRx, qform_allOnesMatrix, hsum] at hnonneg
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := hmr.ne'
  have hscaled : 0 ≤ (t - (1 / (m : ℝ)) * t ^ 2) * (m : ℝ) :=
    mul_nonneg hnonneg hmr.le
  have hfactor :
      (t - (1 / (m : ℝ)) * t ^ 2) * (m : ℝ) = t * ((m : ℝ) - t) := by
    field_simp
  rw [hfactor] at hscaled
  change t ≤ (m : ℝ)
  nlinarith

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Tilt.Potential =====
section

/-!
# Adaptive potential

This module defines the unconstrained scalar-coordinate potential and proves its continuity and
symmetric trial-point bound.
-/

namespace WeakSimplex

noncomputable section

open scoped BigOperators InnerProductSpace Topology

def displacement {m : ℕ} (c : ℝ) (s : Coord m) : Coord m :=
  coordinateMap H s - c • allOnesVector m

def adaptivePotential {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (s : Coord m) : ℝ :=
  ∑ i, localLogMass (s i) - 1 / 2 * qform R⁻¹ (displacement c s)

lemma continuous_H : Continuous H := by
  rw [continuous_iff_continuousAt]
  exact fun s ↦ (hasDerivAt_H s).continuousAt

lemma continuous_localLogMass : Continuous localLogMass := by
  rw [continuous_iff_continuousAt]
  exact fun s ↦ (hasDerivAt_localLogMass s).continuousAt

lemma continuous_displacement {m : ℕ} (c : ℝ) :
    Continuous (displacement (m := m) c) := by
  have hmap : Continuous (coordinateMap H : Coord m → Coord m) := by
    unfold coordinateMap Coord.ofFun
    apply (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    apply continuous_pi
    intro i
    exact continuous_H.comp (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)
  exact hmap.sub continuous_const

lemma continuous_adaptivePotential {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    Continuous (adaptivePotential R c) := by
  have hlocal : Continuous (fun s : Coord m ↦ ∑ i, localLogMass (s i)) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_localLogMass.comp
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)
  have hdisp := continuous_displacement (m := m) c
  unfold adaptivePotential qform matrixMul
  exact hlocal.sub (continuous_const.mul
    (hdisp.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹).continuous.comp hdisp)))

lemma adaptivePotential_trial_ge
    {m : ℕ} (hm : 0 < m)
    {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef)
    (hdom : (R - (1 / (m : ℝ)) • allOnesMatrix m).PosSemidef)
    (c : ℝ) :
    (m : ℝ) * Real.log (normalCDF c) ≤
      adaptivePotential R c (c • allOnesVector m) := by
  have hdisp : displacement c (c • allOnesVector m) = r c • allOnesVector m := by
    ext i
    simp [displacement, H]
  have hsum :
      (∑ i, localLogMass ((c • allOnesVector m) i)) =
        (m : ℝ) * localLogMass c := by
    simp [allOnesVector]
  have hq := rankOne_inverse_bound hm hR hdom
  rw [adaptivePotential, hdisp, qform_smul, hsum, localLogMass]
  nlinarith [sq_nonneg (r c)]

end

end WeakSimplex


end


-- ===== module Solutions.WSC.Tilt.CompactMaximizer =====
section

/-!
# Compact superlevels and an adaptive-potential maximizer

This module bounds every negative superlevel of the adaptive potential, proves its compactness,
and obtains a global maximizer with the symmetric trial-point value bound.
-/

namespace WeakSimplex

noncomputable section

open scoped BigOperators

private lemma sum_localLogMass_le_single {m : ℕ} (s : Coord m) (i : Fin m) :
    (∑ j, localLogMass (s j)) ≤ localLogMass (s i) := by
  have hrest : (∑ j ∈ Finset.univ.erase i, localLogMass (s j)) ≤ 0 := by
    exact Finset.sum_nonpos fun j _ ↦ (localLogMass_neg (s j)).le
  calc
    (∑ j, localLogMass (s j)) =
        (∑ j ∈ Finset.univ.erase i, localLogMass (s j)) + localLogMass (s i) := by
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    _ ≤ 0 + localLogMass (s i) := by linarith
    _ = localLogMass (s i) := zero_add _

private lemma isBounded_adaptivePotential_superlevel
    {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (c L : ℝ) (hL : L < 0) :
    Bornology.IsBounded {s : Coord m | L ≤ adaptivePotential R c s} := by
  classical
  obtain ⟨κ, hκ, hcoerc⟩ := posDef_quadratic_coercive hR.inv
  obtain ⟨B, hB⟩ := Filter.eventually_atBot.1
    (localLogMass_tendsto_atBot.eventually_lt_atBot L)
  let W : ℝ := Real.sqrt ((-2 * L) / κ)
  let U : ℝ := W + c
  let C : ℝ := max |B| |U|
  have hC : 0 ≤ C := (abs_nonneg B).trans (le_max_left _ _)
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt ((m : ℝ) * C ^ 2), ?_⟩
  intro s hs
  let w : Coord m := displacement c s
  have hsum_nonpos : (∑ i, localLogMass (s i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ (localLogMass_neg (s i)).le
  have hqnonneg : 0 ≤ qform R⁻¹ w := qform_nonneg_of_posSemidef hR.inv.posSemidef w
  have hqle : qform R⁻¹ w ≤ -2 * L := by
    change L ≤ (∑ i, localLogMass (s i)) - 1 / 2 * qform R⁻¹ w at hs
    linarith
  have hwnorm_sq : ‖w‖ ^ 2 ≤ (-2 * L) / κ := by
    apply (le_div_iff₀ hκ).2
    simpa only [mul_comm] using (hcoerc w).trans hqle
  have hquot_nonneg : 0 ≤ (-2 * L) / κ := div_nonneg (by linarith) hκ.le
  have hwnorm : ‖w‖ ≤ W := by
    dsimp only [W]
    nlinarith [Real.sq_sqrt hquot_nonneg, norm_nonneg w,
      Real.sqrt_nonneg ((-2 * L) / κ)]
  have hscoord : ∀ i : Fin m, |s i| ≤ C := by
    intro i
    have hpot_le : adaptivePotential R c s ≤ localLogMass (s i) := by
      rw [adaptivePotential]
      nlinarith [sum_localLogMass_le_single s i, hqnonneg]
    have hlocal : L ≤ localLogMass (s i) := hs.trans hpot_le
    have hlower : B < s i := by
      by_contra hnot
      have htail := hB (s i) (le_of_not_gt hnot)
      linarith
    have hwcoord : w i ≤ W := by
      have habs : |w i| ≤ ‖w‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i
      exact (le_abs_self (w i)).trans (habs.trans hwnorm)
    have hupper : s i ≤ U := by
      have hsH : s i < H (s i) := by
        rw [H]
        linarith [r_pos (s i)]
      have hH : H (s i) = w i + c := by
        simp [w, displacement]
      dsimp only [U]
      rw [hH] at hsH
      linarith
    apply abs_le.2
    constructor
    · exact (neg_le_neg (le_max_left |B| |U|)).trans
        ((neg_abs_le B).trans hlower.le)
    · exact hupper.trans ((le_abs_self U).trans (le_max_right |B| |U|))
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    (∑ i, ‖s i‖ ^ 2) ≤ ∑ _i : Fin m, C ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (sq_le_sq₀ (norm_nonneg _) hC).2
      simpa only [Real.norm_eq_abs] using hscoord i
    _ = (m : ℝ) * C ^ 2 := by simp

lemma isCompact_adaptivePotential_superlevel
    {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (c L : ℝ) (hL : L < 0) :
    IsCompact {s : Coord m | L ≤ adaptivePotential R c s} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le continuous_const (continuous_adaptivePotential R c)
  · exact isBounded_adaptivePotential_superlevel hR c L hL

theorem exists_adaptivePotential_maximizer
    {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : R.PosDef)
    (c : ℝ) :
    ∃ sStar : Coord m,
      ∀ s : Coord m, adaptivePotential R c s ≤ adaptivePotential R c sStar := by
  let base : Coord m := 0
  let baseValue : ℝ := adaptivePotential R c base
  let L : ℝ := baseValue - 1
  let K : Set (Coord m) := {s | L ≤ adaptivePotential R c s}
  have hbaseValue : baseValue ≤ 0 := by
    have hsum : (∑ i, localLogMass (base i)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ (localLogMass_neg (base i)).le
    have hq : 0 ≤ qform R⁻¹ (displacement c base) :=
      qform_nonneg_of_posSemidef hR.inv.posSemidef _
    dsimp only [baseValue]
    rw [adaptivePotential]
    linarith
  have hL : L < 0 := by
    dsimp only [L]
    linarith
  have hbaseK : base ∈ K := by
    change L ≤ adaptivePotential R c base
    dsimp only [L, baseValue]
    linarith
  have hKcompact : IsCompact K := by
    dsimp only [K]
    exact isCompact_adaptivePotential_superlevel hR c L hL
  obtain ⟨sStar, hsStarK, hsStarMax⟩ := hKcompact.exists_isMaxOn
    ⟨base, hbaseK⟩ (continuous_adaptivePotential R c).continuousOn
  refine ⟨sStar, fun s ↦ ?_⟩
  by_cases hsK : s ∈ K
  · exact (isMaxOn_iff.mp hsStarMax) s hsK
  · have hsbelow : adaptivePotential R c s < L := by
      simpa only [K, Set.mem_setOf_eq, not_le] using hsK
    exact (hsbelow.trans_le hsStarK).le

theorem exists_adaptivePotential_maximizer_with_value
    {m : ℕ} (hm : 0 < m)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : R.PosDef)
    (hdom : (R - (1 / (m : ℝ)) • allOnesMatrix m).PosSemidef)
    (c : ℝ) :
    ∃ sStar : Coord m,
      (∀ s : Coord m, adaptivePotential R c s ≤ adaptivePotential R c sStar) ∧
      (m : ℝ) * Real.log (normalCDF c) ≤ adaptivePotential R c sStar := by
  obtain ⟨sStar, hmax⟩ := exists_adaptivePotential_maximizer R hR c
  refine ⟨sStar, hmax, ?_⟩
  exact (adaptivePotential_trial_ge hm hR hdom c).trans
    (hmax (c • allOnesVector m))

end

end WeakSimplex


end


-- ===== module Solutions.WSC.Tilt.Stationarity =====
section

/-!
# Coordinate stationarity of the adaptive potential

This module differentiates the adaptive potential along one coordinate line, derives the
stationarity and compatibility equations at a global maximizer, and rewrites its value in the
adaptive-witness form.
-/

namespace WeakSimplex

noncomputable section

open scoped BigOperators InnerProductSpace

private def coordinateLineApply {m : ℕ}
    (s : Coord m) (i j : Fin m) : ℝ → ℝ :=
  (fun _ => s j) + fun t => t * if j = i then 1 else 0

/-- The affine line through `s` in the `i`-th coordinate direction. -/
def coordinateLine {m : ℕ}
    (s : Coord m) (i : Fin m) (t : ℝ) : Coord m :=
  Coord.ofFun fun j => s j + t * if j = i then 1 else 0

/-- Evaluation of a coordinate line at a coordinate. -/
@[simp]
lemma coordinateLine_apply {m : ℕ}
    (s : Coord m) (i j : Fin m) (t : ℝ) :
    coordinateLine s i t j = s j + t * if j = i then 1 else 0 :=
  rfl

/-- A coordinate line passes through its base point at parameter zero. -/
@[simp]
lemma coordinateLine_zero {m : ℕ} (s : Coord m) (i : Fin m) :
    coordinateLine s i 0 = s := by
  apply PiLp.ext
  intro j
  simp

private lemma hasDerivAt_coordinateLineApply {m : ℕ}
    (s : Coord m) (i j : Fin m) :
    HasDerivAt (coordinateLineApply s i j) (if j = i then 1 else 0) 0 := by
  have h :=
    (hasDerivAt_const (x := (0 : ℝ)) (s j)).add
      ((hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).mul_const (if j = i then 1 else 0))
  simpa only [coordinateLineApply, id_eq, zero_add, one_mul] using h

private def coordinateLineH {m : ℕ}
    (s : Coord m) (i j : Fin m) : ℝ → ℝ :=
  H ∘ coordinateLineApply s i j

private def coordinateLineLocalLogMass {m : ℕ}
    (s : Coord m) (i j : Fin m) : ℝ → ℝ :=
  localLogMass ∘ coordinateLineApply s i j

private lemma hasDerivAt_H_coordinateLineApply {m : ℕ}
    (s : Coord m) (i j : Fin m) :
    HasDerivAt (coordinateLineH s i j)
      ((1 - s j * r (s j) - (r (s j)) ^ 2) * if j = i then 1 else 0) 0 := by
  have h := (hasDerivAt_H (coordinateLineApply s i j 0)).comp 0
    (hasDerivAt_coordinateLineApply s i j)
  simpa only [coordinateLineH, coordinateLineApply, Pi.add_apply, id_eq, zero_mul,
    add_zero] using h

private lemma hasDerivAt_localLogMass_coordinateLineApply {m : ℕ}
    (s : Coord m) (i j : Fin m) :
    HasDerivAt (coordinateLineLocalLogMass s i j)
      (r (s j) * (1 - s j * r (s j) - (r (s j)) ^ 2) *
        if j = i then 1 else 0) 0 := by
  have h := (hasDerivAt_localLogMass (coordinateLineApply s i j 0)).comp 0
    (hasDerivAt_coordinateLineApply s i j)
  simpa only [coordinateLineLocalLogMass, coordinateLineApply, Pi.add_apply, id_eq,
    zero_mul, add_zero] using h

private def coordinateLineLocalSum {m : ℕ}
    (s : Coord m) (i : Fin m) : ℝ → ℝ :=
  fun t => ∑ j, coordinateLineLocalLogMass s i j t

private lemma hasDerivAt_coordinateLineLocalSum {m : ℕ}
    (s : Coord m) (i : Fin m) :
    HasDerivAt (coordinateLineLocalSum s i)
      (r (s i) * (1 - s i * r (s i) - (r (s i)) ^ 2)) 0 := by
  classical
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    hasDerivAt_localLogMass_coordinateLineApply s i j
  have hderiv :
      (∑ j, r (s j) * (1 - s j * r (s j) - (r (s j)) ^ 2) *
        if j = i then 1 else 0) =
        r (s i) * (1 - s i * r (s i) - (r (s i)) ^ 2) := by
    simp
  exact (hsum.congr_deriv hderiv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)

private lemma matrixMul_apply_sum {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (x : Coord m) (j : Fin m) :
    matrixMul A x j = ∑ k, A j k * x k := by
  rw [show x = Coord.ofFun (fun k => x k) by
    exact (Coord.ofFun_toFun x).symm]
  simp [Matrix.mulVec, dotProduct]

private def coordinateLineDisplacement {m : ℕ}
    (c : ℝ) (s : Coord m) (i j : Fin m) : ℝ → ℝ :=
  fun t => coordinateLineH s i j t - c

private lemma coordinateLineDisplacement_zero {m : ℕ}
    (c : ℝ) (s : Coord m) (i j : Fin m) :
    coordinateLineDisplacement c s i j 0 = displacement c s j := by
  simp [coordinateLineDisplacement, coordinateLineH, coordinateLineApply, displacement]

private lemma hasDerivAt_coordinateLineDisplacement {m : ℕ}
    (c : ℝ) (s : Coord m) (i j : Fin m) :
    HasDerivAt (coordinateLineDisplacement c s i j)
      ((1 - s j * r (s j) - (r (s j)) ^ 2) * if j = i then 1 else 0) 0 := by
  have h := (hasDerivAt_H_coordinateLineApply s i j).sub_const c
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private def coordinateLineMatrixRow {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (s : Coord m) (i j : Fin m) : ℝ → ℝ :=
  fun t => ∑ k, A j k * coordinateLineDisplacement c s i k t

private lemma coordinateLineMatrixRow_zero {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (s : Coord m) (i j : Fin m) :
    coordinateLineMatrixRow A c s i j 0 = matrixMul A (displacement c s) j := by
  simp only [coordinateLineMatrixRow, coordinateLineDisplacement_zero]
  exact (matrixMul_apply_sum A (displacement c s) j).symm

private lemma hasDerivAt_coordinateLineMatrixRow {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (s : Coord m) (i j : Fin m) :
    HasDerivAt (coordinateLineMatrixRow A c s i j)
      (A j i * (1 - s i * r (s i) - (r (s i)) ^ 2)) 0 := by
  classical
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hasDerivAt_coordinateLineDisplacement c s i k).const_mul (A j k)
  have hderiv :
      (∑ k, A j k *
        ((1 - s k * r (s k) - (r (s k)) ^ 2) * if k = i then 1 else 0)) =
        A j i * (1 - s i * r (s i) - (r (s i)) ^ 2) := by
    simp
  exact (hsum.congr_deriv hderiv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)

private def coordinateLineQformTerm {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (s : Coord m) (i j : Fin m) : ℝ → ℝ :=
  coordinateLineDisplacement c s i j * coordinateLineMatrixRow A c s i j

private lemma hasDerivAt_coordinateLineQformTerm {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (s : Coord m) (i j : Fin m) :
    HasDerivAt (coordinateLineQformTerm A c s i j)
      (((1 - s j * r (s j) - (r (s j)) ^ 2) * if j = i then 1 else 0) *
          matrixMul A (displacement c s) j +
        displacement c s j *
          (A j i * (1 - s i * r (s i) - (r (s i)) ^ 2))) 0 := by
  have h := (hasDerivAt_coordinateLineDisplacement c s i j).mul
    (hasDerivAt_coordinateLineMatrixRow A c s i j)
  simpa only [coordinateLineQformTerm, coordinateLineDisplacement_zero,
    coordinateLineMatrixRow_zero] using h

private def coordinateLineQform {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (s : Coord m) (i : Fin m) : ℝ → ℝ :=
  fun t => ∑ j, coordinateLineQformTerm A c s i j t

private lemma hasDerivAt_coordinateLineQform {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    (c : ℝ) (s : Coord m) (i : Fin m) :
    HasDerivAt (coordinateLineQform A c s i)
      (2 * (1 - s i * r (s i) - (r (s i)) ^ 2) *
        matrixMul A (displacement c s) i) 0 := by
  classical
  let D : Fin m → ℝ := fun j => 1 - s j * r (s j) - (r (s j)) ^ 2
  let w : Coord m := displacement c s
  let v : Coord m := matrixMul A w
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    hasDerivAt_coordinateLineQformTerm A c s i j
  have hfirst :
      (∑ j, (D j * (if j = i then 1 else 0)) * v j) = D i * v i := by
    simp
  have hsecond :
      (∑ j, w j * (A j i * D i)) = D i * v i := by
    rw [show v i = ∑ j, A i j * w j by
      exact matrixMul_apply_sum A w i]
    calc
      (∑ j, w j * (A j i * D i)) = ∑ j, D i * (A i j * w j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hA.apply i j]
        ring
      _ = D i * ∑ j, A i j * w j := by rw [Finset.mul_sum]
  have hderiv :
      (∑ j,
        ((D j * (if j = i then 1 else 0)) * v j + w j * (A j i * D i))) =
        2 * D i * v i := by
    rw [Finset.sum_add_distrib, hfirst, hsecond]
    ring
  have hsum' := hsum.congr_deriv (by simpa only [D, w, v] using hderiv)
  exact hsum'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private lemma coordinateLineQform_eq {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (s : Coord m) (i : Fin m) (t : ℝ) :
    coordinateLineQform A c s i t =
      qform A (displacement c (coordinateLine s i t)) := by
  rw [qform_eq_dotProduct]
  simp [coordinateLineQform, coordinateLineQformTerm, coordinateLineMatrixRow,
    coordinateLineDisplacement, coordinateLineH, coordinateLine, coordinateLineApply,
    displacement, dotProduct, Matrix.mulVec]

private lemma coordinateLineLocalSum_eq {m : ℕ}
    (s : Coord m) (i : Fin m) (t : ℝ) :
    coordinateLineLocalSum s i t =
      ∑ j, localLogMass (coordinateLine s i t j) := by
  rfl

/-- The adaptive potential restricted to the `i`-th coordinate line through `s`. -/
def adaptivePotentialCoordinateLine {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (s : Coord m) (i : Fin m) : ℝ → ℝ :=
  fun t => adaptivePotential R c (coordinateLine s i t)

/-- The coordinate-line derivative of the adaptive potential at its base point. -/
lemma hasDerivAt_adaptivePotentialCoordinateLine
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (c : ℝ) (s : Coord m) (i : Fin m) :
    HasDerivAt (adaptivePotentialCoordinateLine R c s i)
      ((1 - s i * r (s i) - (r (s i)) ^ 2) *
        (r (s i) - matrixMul R⁻¹ (displacement c s) i)) 0 := by
  have hsymm : (R⁻¹).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hR.inv.isHermitian
  have hlocal := hasDerivAt_coordinateLineLocalSum s i
  have hq := hasDerivAt_coordinateLineQform hsymm c s i
  have h := hlocal.sub (hq.const_mul (1 / 2))
  have hderiv :
      r (s i) * (1 - s i * r (s i) - (r (s i)) ^ 2) -
          (1 / 2) *
            (2 * (1 - s i * r (s i) - (r (s i)) ^ 2) *
              matrixMul R⁻¹ (displacement c s) i) =
        (1 - s i * r (s i) - (r (s i)) ^ 2) *
          (r (s i) - matrixMul R⁻¹ (displacement c s) i) := by
    ring
  apply (h.congr_deriv hderiv).congr_of_eventuallyEq
  filter_upwards with t
  simp only [Pi.sub_apply]
  unfold adaptivePotentialCoordinateLine adaptivePotential
  rw [← coordinateLineLocalSum_eq, ← coordinateLineQform_eq]

/-- Every coordinate derivative of the adaptive potential vanishes at a global maximizer. -/
lemma adaptivePotential_stationary_coordinate
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (c : ℝ) (s : Coord m)
    (hmax : ∀ t : Coord m,
      adaptivePotential R c t ≤ adaptivePotential R c s)
    (i : Fin m) :
    r (s i) = matrixMul R⁻¹ (displacement c s) i := by
  have hlocal : IsLocalMax (adaptivePotentialCoordinateLine R c s i) 0 := by
    filter_upwards with t
    unfold adaptivePotentialCoordinateLine
    simpa only [coordinateLine_zero] using hmax (coordinateLine s i t)
  have hzero := hlocal.hasDerivAt_eq_zero
    (hasDerivAt_adaptivePotentialCoordinateLine hR c s i)
  nlinarith [H_deriv_pos (s i)]

/-- Coordinate stationarity as a vector inverse-displacement identity. -/
lemma coordinateMap_r_eq_inv_displacement
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (c : ℝ) (s : Coord m)
    (hmax : ∀ t : Coord m,
      adaptivePotential R c t ≤ adaptivePotential R c s) :
    coordinateMap r s = matrixMul R⁻¹ (displacement c s) := by
  apply PiLp.ext
  intro i
  exact adaptivePotential_stationary_coordinate hR c s hmax i

/-- A global maximizer and its reciprocal-Mills coordinates satisfy adaptive compatibility. -/
lemma adaptivePotential_compatibility
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (c : ℝ) (s : Coord m)
    (hmax : ∀ t : Coord m,
      adaptivePotential R c t ≤ adaptivePotential R c s) :
    s + coordinateMap r s - matrixMul R (coordinateMap r s) =
      c • allOnesVector m := by
  have hinv := coordinateMap_r_eq_inv_displacement hR c s hmax
  have hmul : matrixMul R (coordinateMap r s) = displacement c s := by
    rw [hinv]
    exact matrixMul_inv_right hR (displacement c s)
  rw [hmul]
  apply PiLp.ext
  intro i
  simp [displacement, H]

/-- Rewrite the adaptive-potential value at a global maximizer in witness coordinates. -/
lemma adaptivePotential_value_identity
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (c : ℝ) (s : Coord m)
    (hmax : ∀ t : Coord m,
      adaptivePotential R c t ≤ adaptivePotential R c s) :
    adaptivePotential R c s =
      (∑ i, Real.log (normalCDF (s i))) +
        (⟪coordinateMap r s, coordinateMap r s⟫_ℝ -
          ⟪coordinateMap r s, matrixMul R (coordinateMap r s)⟫_ℝ) / 2 := by
  let a : Coord m := coordinateMap r s
  have hinv : a = matrixMul R⁻¹ (displacement c s) := by
    exact coordinateMap_r_eq_inv_displacement hR c s hmax
  have hmul : matrixMul R a = displacement c s := by
    rw [hinv]
    exact matrixMul_inv_right hR (displacement c s)
  have hq : qform R⁻¹ (displacement c s) = ⟪a, matrixMul R a⟫_ℝ := by
    calc
      qform R⁻¹ (displacement c s) =
          ⟪displacement c s, matrixMul R⁻¹ (displacement c s)⟫_ℝ := rfl
      _ = ⟪matrixMul R a, a⟫_ℝ := by rw [hmul, hinv]
      _ = ⟪a, matrixMul R a⟫_ℝ := real_inner_comm _ _
  have hsquares : (∑ i, (r (s i)) ^ 2) = ⟪a, a⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp [a, pow_two]
  have hlocal :
      (∑ i, localLogMass (s i)) =
        (∑ i, Real.log (normalCDF (s i))) + ⟪a, a⟫_ℝ / 2 := by
    simp only [localLogMass, Finset.sum_add_distrib]
    rw [← Finset.sum_div]
    rw [hsquares]
  rw [adaptivePotential, hlocal, hq]
  dsimp only [a]
  ring

end

end WeakSimplex


end


-- ===== module Solutions.WSC.Tilt.AdaptiveWitnesses =====
section

/-!
# Adaptive witnesses

This module packages a global adaptive-potential maximizer into the compatibility and value data
used by the lower-orthant comparison.
-/

namespace WeakSimplex

noncomputable section

open scoped BigOperators InnerProductSpace

/-- Coordinate and tilt data satisfying adaptive compatibility and the benchmark value bound. -/
structure AdaptiveWitnesses {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) where
  s : Coord m
  a : Coord m
  a_eq_r : ∀ i, a i = r (s i)
  a_pos : ∀ i, 0 < a i
  compatibility : s + a - matrixMul R a = c • allOnesVector m
  value_bound :
    (∑ i, Real.log (normalCDF (s i))) +
        (⟪a, a⟫_ℝ - ⟪a, matrixMul R a⟫_ℝ) / 2 ≥
      (m : ℝ) * Real.log (normalCDF c)

/-- Positive-definite rank-one domination produces adaptive witnesses at every threshold. -/
theorem exists_adaptiveWitnesses
    {m : ℕ} (hm : 0 < m)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : R.PosDef)
    (hdom : (R - (1 / (m : ℝ)) • allOnesMatrix m).PosSemidef)
    (c : ℝ) :
    Nonempty (AdaptiveWitnesses R c) := by
  obtain ⟨s, hmax, hvalue⟩ :=
    exists_adaptivePotential_maximizer_with_value hm R hR hdom c
  let a : Coord m := coordinateMap r s
  refine ⟨{
    s := s
    a := a
    a_eq_r := fun i => rfl
    a_pos := fun i => r_pos (s i)
    compatibility := ?_
    value_bound := ?_
  }⟩
  · simpa only [a] using adaptivePotential_compatibility hR c s hmax
  · rw [adaptivePotential_value_identity hR c s hmax] at hvalue
    simpa only [a] using hvalue

end

end WeakSimplex


end


-- ===== module Solutions.WSC.Tilt.TiltedHalfLine =====
section

/-!
# Centered tilted half-lines

This module defines the truncated exponential factors used after adaptive tilting and verifies their
measurability, boundedness, log-concavity, Gaussian mass, and zero barycenter.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WeakSimplex

/-- A one-dimensional exponential tilt, truncated to a lower half-line. -/
def tiltedHalfLine (a b x : ℝ) : ℝ :=
  (Set.Iic b).indicator (fun y ↦ Real.exp (a * y)) x

theorem measurable_tiltedHalfLine (a b : ℝ) :
    Measurable (tiltedHalfLine a b) := by
  exact (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id)).indicator measurableSet_Iic

theorem tiltedHalfLine_nonneg (a b x : ℝ) :
    0 ≤ tiltedHalfLine a b x := by
  by_cases hx : x ∈ Set.Iic b
  · simp [tiltedHalfLine, hx, Real.exp_nonneg]
  · simp [tiltedHalfLine, hx]

theorem tiltedHalfLine_ne_zero (a b : ℝ) :
    tiltedHalfLine a b b ≠ 0 := by
  simp [tiltedHalfLine, Real.exp_ne_zero]

theorem isBounded_range_tiltedHalfLine {a b : ℝ} (ha : 0 ≤ a) :
    Bornology.IsBounded (Set.range (tiltedHalfLine a b)) := by
  apply (Metric.isBounded_Icc (0 : ℝ) (Real.exp (a * b))).subset
  rintro y ⟨x, rfl⟩
  refine ⟨tiltedHalfLine_nonneg a b x, ?_⟩
  by_cases hx : x ∈ Set.Iic b
  · rw [tiltedHalfLine, Set.indicator_of_mem hx]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha)
  · simp [tiltedHalfLine, hx, Real.exp_nonneg]

theorem integrable_tiltedHalfLine {a b : ℝ} (ha : 0 ≤ a) :
    Integrable (tiltedHalfLine a b) (gaussianReal 0 1) := by
  refine Integrable.mono' (integrable_const (Real.exp (a * b)))
    (measurable_tiltedHalfLine a b).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (tiltedHalfLine_nonneg a b x)]
  by_cases hx : x ∈ Set.Iic b
  · rw [tiltedHalfLine, Set.indicator_of_mem hx]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha)
  · simp [tiltedHalfLine, hx, Real.exp_nonneg]

private theorem isLogConcave_expLinear (a : ℝ) :
    IsLogConcave (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (a * x))) := by
  intro t ht_pos ht_lt x y
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  simp only [smul_eq_mul]
  ring_nf
  exact le_rfl

theorem isLogConcave_tiltedHalfLine (a b : ℝ) :
    IsLogConcave (fun x ↦ ENNReal.ofReal (tiltedHalfLine a b x)) := by
  have hmul := (isLogConcave_expLinear a).mul
    (isLogConcave_convexIndicator (convex_Iic b))
  convert hmul using 1
  funext x
  by_cases hx : x ∈ Set.Iic b
  · simp [tiltedHalfLine, convexIndicator, hx]
  · simp [tiltedHalfLine, convexIndicator, hx]

private theorem lintegral_exp_sub_sq_half_Iic (a s : ℝ) :
    (∫⁻ x in Set.Iic (s + a),
        ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2))
      ∂gaussianReal 0 1) = ENNReal.ofReal (normalCDF s) := by
  have hmap : (gaussianReal 0 1).map (fun x ↦ x + a) =
      gaussianReal a 1 := by
    simpa only [zero_add] using
      ProbabilityTheory.gaussianReal_map_add_const
        (μ := 0) (v := 1) a
  have hpre : (fun x : ℝ ↦ x + a) ⁻¹' Set.Iic (s + a) =
      Set.Iic s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro hx <;> linarith
  rw [← withDensity_apply _ measurableSet_Iic,
    gaussianReal_withDensity_exp_shift,
    ← hmap,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    hpre, ← normalCDF_eq_measure_Iic]

private theorem lintegral_tiltedHalfLine (a s : ℝ) :
    (∫⁻ x, ENNReal.ofReal (tiltedHalfLine a (s + a) x)
      ∂gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2) * normalCDF s) := by
  have hindicator :
      (fun x ↦ ENNReal.ofReal (tiltedHalfLine a (s + a) x)) =
        (Set.Iic (s + a)).indicator
          (fun x ↦ ENNReal.ofReal (Real.exp (a * x))) := by
    funext x
    by_cases hx : x ∈ Set.Iic (s + a)
    · simp [tiltedHalfLine, hx]
    · simp [tiltedHalfLine, hx]
  have hfactor : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (a * x)) =
        ENNReal.ofReal (Real.exp (a ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  rw [hindicator, lintegral_indicator measurableSet_Iic]
  simp_rw [hfactor]
  rw [lintegral_const_mul]
  · rw [lintegral_exp_sub_sq_half_Iic,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · fun_prop

theorem integral_tiltedHalfLine {a s : ℝ} (ha : 0 ≤ a) :
    (∫ x, tiltedHalfLine a (s + a) x ∂gaussianReal 0 1) =
      Real.exp (a ^ 2 / 2) * normalCDF s := by
  apply (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (tiltedHalfLine_nonneg a (s + a)))
    (mul_nonneg (Real.exp_nonneg _) (normalCDF_pos s).le)).mp
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_tiltedHalfLine ha)
    (ae_of_all _ (tiltedHalfLine_nonneg a (s + a))),
    lintegral_tiltedHalfLine]

private theorem integral_id_Iic_gaussianReal (s : ℝ) :
    (∫ x in Set.Iic s, x ∂gaussianReal 0 1) = -normalPDF s := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setIntegral_withDensity_eq_setIntegral_toReal_smul]
  · simpa only [normalPDF, gaussianPDF, ENNReal.toReal_ofReal
      (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _), smul_eq_mul, mul_comm]
      using truncated_first_moment s
  · exact ProbabilityTheory.measurable_gaussianPDF 0 1
  · exact ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top
  · exact measurableSet_Iic

private theorem integral_id_Iic_shifted_gaussianReal (a s : ℝ) :
    (∫ x in Set.Iic (s + a), x ∂gaussianReal a 1) =
      -normalPDF s + a * normalCDF s := by
  have hmap : (gaussianReal 0 1).map (fun x ↦ x + a) =
      gaussianReal a 1 := by
    simpa only [zero_add] using
      ProbabilityTheory.gaussianReal_map_add_const
        (μ := 0) (v := 1) a
  have hpre : (fun x : ℝ ↦ x + a) ⁻¹' Set.Iic (s + a) =
      Set.Iic s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro hx <;> linarith
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    exact (ProbabilityTheory.memLp_id_gaussianReal
      (μ := 0) (v := 1) 1).integrable (by norm_num)
  have hmeasure : (gaussianReal 0 1).real (Set.Iic s) =
      normalCDF s := by
    rw [measureReal_def, ← normalCDF_eq_measure_Iic,
      ENNReal.toReal_ofReal (normalCDF_pos s).le]
  rw [← hmap, setIntegral_map measurableSet_Iic (by fun_prop) (by fun_prop),
    hpre, integral_add hid.integrableOn (integrable_const a),
    integral_id_Iic_gaussianReal, integral_const,
    measureReal_restrict_apply_univ, hmeasure]
  simp only [smul_eq_mul]
  ring

private theorem integral_mul_exp_sub_sq_half_Iic (a s : ℝ) :
    (∫ x in Set.Iic (s + a),
        x * Real.exp (a * x - a ^ 2 / 2)
      ∂gaussianReal 0 1) =
      -normalPDF s + a * normalCDF s := by
  let rho : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2))
  have hrho : Measurable rho := by
    dsimp only [rho]
    fun_prop
  have hrho_top : ∀ᵐ x ∂(gaussianReal 0 1).restrict (Set.Iic (s + a)),
      rho x < ∞ := by
    exact ae_of_all _ fun _ ↦ by
      simp [rho, ENNReal.ofReal_lt_top]
  calc
    (∫ x in Set.Iic (s + a),
          x * Real.exp (a * x - a ^ 2 / 2)
        ∂gaussianReal 0 1) =
        ∫ x in Set.Iic (s + a), (rho x).toReal • x
          ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [rho, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
      ring
    _ = ∫ x in Set.Iic (s + a), x
          ∂(gaussianReal 0 1).withDensity rho := by
      exact (setIntegral_withDensity_eq_setIntegral_toReal_smul
        hrho hrho_top (fun x : ℝ ↦ x) measurableSet_Iic).symm
    _ = ∫ x in Set.Iic (s + a), x ∂gaussianReal a 1 := by
      rw [show (gaussianReal 0 1).withDensity rho = gaussianReal a 1 by
        simpa only [rho] using
          gaussianReal_withDensity_exp_shift a]
    _ = -normalPDF s + a * normalCDF s :=
      integral_id_Iic_shifted_gaussianReal a s

theorem integral_mul_tiltedHalfLine (a s : ℝ) :
    (∫ x, x * tiltedHalfLine a (s + a) x ∂gaussianReal 0 1) =
      Real.exp (a ^ 2 / 2) *
        (-normalPDF s + a * normalCDF s) := by
  have hindicator :
      (fun x ↦ x * tiltedHalfLine a (s + a) x) =
        (Set.Iic (s + a)).indicator
          (fun x ↦ x * Real.exp (a * x)) := by
    funext x
    by_cases hx : x ∈ Set.Iic (s + a)
    · simp [tiltedHalfLine, hx]
    · simp [tiltedHalfLine, hx]
  have hfactor : ∀ x : ℝ,
      x * Real.exp (a * x) = Real.exp (a ^ 2 / 2) *
        (x * Real.exp (a * x - a ^ 2 / 2)) := by
    intro x
    rw [show Real.exp (a ^ 2 / 2) *
        (x * Real.exp (a * x - a ^ 2 / 2)) =
          x * (Real.exp (a ^ 2 / 2) *
            Real.exp (a * x - a ^ 2 / 2)) by ring,
      ← Real.exp_add]
    congr 2
    ring
  rw [hindicator, integral_indicator measurableSet_Iic]
  simp_rw [hfactor]
  rw [integral_const_mul, integral_mul_exp_sub_sq_half_Iic]

/-- The adaptive half-line factor with tilt `r s` and endpoint `H s`. -/
def centeredTiltedHalfLine (s x : ℝ) : ℝ :=
  tiltedHalfLine (r s) (H s) x

theorem measurable_centeredTiltedHalfLine (s : ℝ) :
    Measurable (centeredTiltedHalfLine s) :=
  measurable_tiltedHalfLine (r s) (H s)

theorem centeredTiltedHalfLine_nonneg (s x : ℝ) :
    0 ≤ centeredTiltedHalfLine s x :=
  tiltedHalfLine_nonneg (r s) (H s) x

theorem centeredTiltedHalfLine_ne_zero (s : ℝ) :
    centeredTiltedHalfLine s (H s) ≠ 0 :=
  tiltedHalfLine_ne_zero (r s) (H s)

theorem isBounded_range_centeredTiltedHalfLine (s : ℝ) :
    Bornology.IsBounded (Set.range (centeredTiltedHalfLine s)) := by
  exact isBounded_range_tiltedHalfLine (r_pos s).le

theorem isLogConcave_centeredTiltedHalfLine (s : ℝ) :
    IsLogConcave
      (fun x ↦ ENNReal.ofReal (centeredTiltedHalfLine s x)) :=
  isLogConcave_tiltedHalfLine (r s) (H s)

theorem integrable_centeredTiltedHalfLine (s : ℝ) :
    Integrable (centeredTiltedHalfLine s) (gaussianReal 0 1) := by
  exact integrable_tiltedHalfLine (r_pos s).le

theorem integral_centeredTiltedHalfLine (s : ℝ) :
    (∫ x, centeredTiltedHalfLine s x ∂gaussianReal 0 1) =
      Real.exp ((r s) ^ 2 / 2) * normalCDF s := by
  simpa only [centeredTiltedHalfLine, H] using
    integral_tiltedHalfLine (a := r s) (s := s) (r_pos s).le

theorem integral_centeredTiltedHalfLine_pos (s : ℝ) :
    0 < ∫ x, centeredTiltedHalfLine s x ∂gaussianReal 0 1 := by
  rw [integral_centeredTiltedHalfLine]
  exact mul_pos (Real.exp_pos _) (normalCDF_pos s)

theorem integral_mul_centeredTiltedHalfLine (s : ℝ) :
    (∫ x, x * centeredTiltedHalfLine s x ∂gaussianReal 0 1) = 0 := by
  rw [show centeredTiltedHalfLine s =
      tiltedHalfLine (r s) (s + r s) by
    funext x
    rfl,
    integral_mul_tiltedHalfLine]
  have hpdf : r s * normalCDF s = normalPDF s := by
    rw [r]
    field_simp [(normalCDF_pos s).ne']
  rw [hpdf]
  ring


end WeakSimplex

end
end


-- ===== module Solutions.WSC.Tilt.EventShift =====
section

/-!
# Adaptive event shift

This module rewrites the shifted coordinatewise adaptive endpoint event as the target
equal-threshold lower orthant.
-/

namespace WeakSimplex

noncomputable section

theorem AdaptiveWitnesses.endpoint_eq_H
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) (i : Fin m) :
    w.s i + w.a i = H (w.s i) := by
  rw [w.a_eq_r]
  rfl

theorem AdaptiveWitnesses.shift_le_endpoint_iff
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) (x : Coord m) :
    (∀ i, (x + matrixMul R w.a) i ≤ w.s i + w.a i) ↔
      x ∈ lowerOrthant c := by
  have hcomp : ∀ i,
      w.s i + w.a i - (matrixMul R w.a) i = c := by
    intro i
    have hi := congrArg (fun y : Coord m ↦ y i) w.compatibility
    change w.s i + w.a i - (matrixMul R w.a) i = c * 1 at hi
    simpa only [mul_one] using hi
  constructor
  · intro h i
    have hi := h i
    have hc := hcomp i
    change x i ≤ c
    change x i + (matrixMul R w.a) i ≤ w.s i + w.a i at hi
    linarith
  · intro h i
    have hi := h i
    have hc := hcomp i
    change x i + (matrixMul R w.a) i ≤ w.s i + w.a i
    linarith

theorem AdaptiveWitnesses.shift_le_H_iff
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) (x : Coord m) :
    (∀ i, (x + matrixMul R w.a) i ≤ H (w.s i)) ↔
      x ∈ lowerOrthant c := by
  simpa only [← w.endpoint_eq_H] using w.shift_le_endpoint_iff x

theorem AdaptiveWitnesses.preimage_adaptiveEndpoints_shift
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) :
    (fun x ↦ x + matrixMul R w.a) ⁻¹'
        {y : Coord m | ∀ i, y i ≤ H (w.s i)} =
      lowerOrthant c := by
  ext x
  exact w.shift_le_H_iff x

end

end WeakSimplex


end


-- ===== module Solutions.WSC.Orthant.AdaptiveReduction =====
section

/-!
# Adaptive lower-orthant reduction

This module packages the endpoint algebra and Gaussian change of measure shared by non-strict and
strict adaptive lower-orthant comparisons.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace WeakSimplex

private def adaptiveEndpointSet
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) : Set (Coord m) :=
  {x | ∀ i, x i ≤ H (w.s i)}

private def adaptiveEndpointIndicator
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) (x : Coord m) : ℝ :=
  (adaptiveEndpointSet w).indicator (fun _ ↦ 1) x

private theorem measurableSet_adaptiveEndpointSet
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) :
    MeasurableSet (adaptiveEndpointSet w) := by
  rw [adaptiveEndpointSet, Set.setOf_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (by fun_prop) measurable_const

private theorem measurable_adaptiveEndpointIndicator
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) :
    Measurable (adaptiveEndpointIndicator w) := by
  exact measurable_const.indicator (measurableSet_adaptiveEndpointSet w)

private theorem centeredTiltedHalfLine_le (s x : ℝ) :
    centeredTiltedHalfLine s x ≤ Real.exp (r s * H s) := by
  by_cases hx : x ≤ H s
  · simp only [centeredTiltedHalfLine, tiltedHalfLine, Set.mem_Iic, hx,
      Set.indicator_of_mem]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (r_pos s).le)
  · simp [centeredTiltedHalfLine, tiltedHalfLine, hx, Real.exp_nonneg]

private theorem adaptiveProduct_nonneg
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) (x : Coord m) :
    0 ≤ ∏ i, centeredTiltedHalfLine (w.s i) (x i) := by
  exact Finset.prod_nonneg fun i _ ↦ centeredTiltedHalfLine_nonneg (w.s i) (x i)

private theorem measurable_adaptiveProduct
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) :
    Measurable (fun x : Coord m ↦
      ∏ i, centeredTiltedHalfLine (w.s i) (x i)) := by
  have hmeas : ∀ S : Finset (Fin m),
      Measurable (fun x : Coord m ↦
        ∏ i ∈ S, centeredTiltedHalfLine (w.s i) (x i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact measurable_const
    | @insert i S hi ih =>
        simp only [Finset.prod_insert hi]
        exact ((measurable_centeredTiltedHalfLine (w.s i)).comp (by
            simpa only [EuclideanSpace.coe_proj] using
              (EuclideanSpace.proj (𝕜 := ℝ) i).measurable)).mul ih
  simpa using hmeas Finset.univ

private theorem integrable_adaptiveProduct
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) :
    Integrable (fun x : Coord m ↦ ∏ i, centeredTiltedHalfLine (w.s i) (x i))
      (multivariateGaussian 0 R) := by
  apply Integrable.of_bound (C := ∏ i, Real.exp (r (w.s i) * H (w.s i)))
  · exact (measurable_adaptiveProduct w).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (adaptiveProduct_nonneg w x)]
    exact Finset.prod_le_prod
      (fun i _ ↦ centeredTiltedHalfLine_nonneg (w.s i) (x i))
      (fun i _ ↦ centeredTiltedHalfLine_le (w.s i) (x i))

private theorem adaptiveProduct_eq_exp_mul_indicator
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) (x : Coord m) :
    (∏ i, centeredTiltedHalfLine (w.s i) (x i)) =
      Real.exp ⟪w.a, x⟫_ℝ * adaptiveEndpointIndicator w x := by
  classical
  by_cases hx : x ∈ adaptiveEndpointSet w
  · have hxi : ∀ i, x i ≤ H (w.s i) := hx
    rw [adaptiveEndpointIndicator, Set.indicator_of_mem hx, mul_one]
    calc
      (∏ i, centeredTiltedHalfLine (w.s i) (x i)) =
          ∏ i, Real.exp (r (w.s i) * x i) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [centeredTiltedHalfLine, tiltedHalfLine, hxi i]
      _ = Real.exp (∑ i, r (w.s i) * x i) :=
        (Real.exp_sum Finset.univ (fun i ↦ r (w.s i) * x i)).symm
      _ = Real.exp ⟪w.a, x⟫_ℝ := by
        congr 1
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i _
        simp [w.a_eq_r, mul_comm]
  · obtain ⟨i, hi⟩ : ∃ i, ¬x i ≤ H (w.s i) := by
      simpa only [adaptiveEndpointSet, Set.mem_setOf_eq] using not_forall.mp hx
    rw [adaptiveEndpointIndicator, Set.indicator_of_notMem hx, mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [centeredTiltedHalfLine, tiltedHalfLine, hi]

private theorem lintegral_adaptiveIndicator_shift
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) :
    (∫⁻ x, ENNReal.ofReal
        (adaptiveEndpointIndicator w (x + matrixMul R w.a))
      ∂multivariateGaussian 0 R) =
      (multivariateGaussian 0 R) (lowerOrthant c) := by
  calc
    (∫⁻ x, ENNReal.ofReal
          (adaptiveEndpointIndicator w (x + matrixMul R w.a))
        ∂multivariateGaussian 0 R) =
        ∫⁻ x, (lowerOrthant c).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
          ∂multivariateGaussian 0 R := by
      congr 1
      funext x
      by_cases hx : x ∈ lowerOrthant c
      · have hshift := (w.shift_le_H_iff x).2 hx
        have hmem : x + matrixMul R w.a ∈ adaptiveEndpointSet w := hshift
        rw [adaptiveEndpointIndicator, Set.indicator_of_mem hmem,
          Set.indicator_of_mem hx]
        norm_num
      · have hshift : ¬∀ i, (x + matrixMul R w.a) i ≤ H (w.s i) := by
          exact mt (w.shift_le_H_iff x).1 hx
        have hmem : x + matrixMul R w.a ∉ adaptiveEndpointSet w := hshift
        rw [adaptiveEndpointIndicator, Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem hx]
        norm_num
    _ = (multivariateGaussian 0 R) (lowerOrthant c) :=
      lintegral_indicator_one (measurableSet_lowerOrthant c)

private theorem lintegral_weighted_adaptiveIndicator
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) :
    (∫⁻ x, ENNReal.ofReal
        (Real.exp (⟪w.a, x⟫_ℝ - qform R w.a / 2) *
          adaptiveEndpointIndicator w x)
      ∂multivariateGaussian 0 R) =
      ENNReal.ofReal
        (Real.exp (-qform R w.a / 2) *
          ∫ x, ∏ i, centeredTiltedHalfLine (w.s i) (x i)
            ∂multivariateGaussian 0 R) := by
  let g : Coord m → ℝ := fun x ↦
    ∏ i, centeredTiltedHalfLine (w.s i) (x i)
  have hg_nonneg : ∀ x, 0 ≤ g x := adaptiveProduct_nonneg w
  have hg_int : Integrable g (multivariateGaussian 0 R) := integrable_adaptiveProduct w
  have hg_meas : Measurable g := measurable_adaptiveProduct w
  calc
    (∫⁻ x, ENNReal.ofReal
          (Real.exp (⟪w.a, x⟫_ℝ - qform R w.a / 2) *
            adaptiveEndpointIndicator w x)
        ∂multivariateGaussian 0 R) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-qform R w.a / 2)) *
          ENNReal.ofReal (g x) ∂multivariateGaussian 0 R := by
      congr 1
      funext x
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
        show Real.exp (-qform R w.a / 2) * g x =
            Real.exp (⟪w.a, x⟫_ℝ - qform R w.a / 2) *
              adaptiveEndpointIndicator w x by
          dsimp only [g]
          rw [adaptiveProduct_eq_exp_mul_indicator]
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring]
    _ = ENNReal.ofReal (Real.exp (-qform R w.a / 2)) *
        ∫⁻ x, ENNReal.ofReal (g x) ∂multivariateGaussian 0 R := by
      rw [lintegral_const_mul]
      exact hg_meas.ennreal_ofReal
    _ = ENNReal.ofReal (Real.exp (-qform R w.a / 2)) *
        ENNReal.ofReal (∫ x, g x ∂multivariateGaussian 0 R) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)]
    _ = ENNReal.ofReal
        (Real.exp (-qform R w.a / 2) *
          ∫ x, ∏ i, centeredTiltedHalfLine (w.s i) (x i)
            ∂multivariateGaussian 0 R) := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem adaptiveProduct_mass_eq
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) :
    (∏ i, ∫ x, centeredTiltedHalfLine (w.s i) x ∂gaussianReal 0 1) =
      Real.exp (⟪w.a, w.a⟫_ℝ / 2) * ∏ i, normalCDF (w.s i) := by
  simp_rw [integral_centeredTiltedHalfLine]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 1
  rw [PiLp.inner_apply]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [w.a_eq_r]
  simp

theorem adaptiveValue_exp_bound
    {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (w : AdaptiveWitnesses R c) :
    normalCDF c ^ m ≤
      Real.exp
        ((⟪w.a, w.a⟫_ℝ - ⟪w.a, matrixMul R w.a⟫_ℝ) / 2) *
        ∏ i, normalCDF (w.s i) := by
  have h := Real.exp_le_exp.mpr w.value_bound
  rw [Real.exp_add, Real.exp_sum] at h
  simp_rw [Real.exp_log (normalCDF_pos _)] at h
  have hc : Real.exp ((m : ℝ) * Real.log (normalCDF c)) = normalCDF c ^ m := by
    rw [show (m : ℝ) * Real.log (normalCDF c) =
        (m : ℕ) * Real.log (normalCDF c) by rfl,
      Real.exp_nat_mul, Real.exp_log (normalCDF_pos c)]
  rw [hc] at h
  simpa only [mul_comm] using h

/-- Rewrite a lower-orthant probability as an adaptively tilted product integral. -/
theorem lowerOrthant_eq_adaptiveProduct
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (c : ℝ) (w : AdaptiveWitnesses R c) :
    (multivariateGaussian 0 R) (lowerOrthant c) =
      ENNReal.ofReal
        (Real.exp (-qform R w.a / 2) *
          ∫ x, ∏ i, centeredTiltedHalfLine (w.s i) (x i)
            ∂multivariateGaussian 0 R) := by
  calc
    (multivariateGaussian 0 R) (lowerOrthant c) =
        ∫⁻ x, ENNReal.ofReal
            (adaptiveEndpointIndicator w (x + matrixMul R w.a))
          ∂multivariateGaussian 0 R :=
      (lintegral_adaptiveIndicator_shift w).symm
    _ = ∫⁻ x, ENNReal.ofReal
          (Real.exp (⟪w.a, x⟫_ℝ - qform R w.a / 2) *
            adaptiveEndpointIndicator w x)
        ∂multivariateGaussian 0 R := by
      exact (integral_exp_inner_sub_quadratic_mul hR w.a
        (measurable_adaptiveEndpointIndicator w)).symm
    _ = ENNReal.ofReal
        (Real.exp (-qform R w.a / 2) *
          ∫ x, ∏ i, centeredTiltedHalfLine (w.s i) (x i)
            ∂multivariateGaussian 0 R) :=
      lintegral_weighted_adaptiveIndicator w

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Orthant.PositiveDefiniteConditional =====
section

/-!
# Conditional positive-definite lower-orthant comparison

This module closes the adaptive branch under the explicit centered-product property that the
product branch will discharge.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace WeakSimplex

/-- A positive-definite weak-simplex covariance satisfies the lower-orthant comparison whenever its
centered product property holds. -/
theorem lowerOrthant_ge_iid_of_posDef_of_centeredProduct
    {m : ℕ} (hm : 0 < m)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : IsWeakSimplexCov R)
    (hpd : R.PosDef)
    (c : ℝ)
    (hcenteredProduct : CenteredProductProperty R) :
    (multivariateGaussian 0 R) (lowerOrthant c) ≥
      (gaussianReal 0 1) (Set.Iic c) ^ m := by
  obtain ⟨w⟩ := exists_adaptiveWitnesses hm R hpd hR.2 c
  let f : Fin m → ℝ → ℝ := fun i ↦ centeredTiltedHalfLine (w.s i)
  have hproduct :
      (∏ i, ∫ x, centeredTiltedHalfLine (w.s i) x ∂gaussianReal 0 1) ≤
        ∫ x, ∏ i, centeredTiltedHalfLine (w.s i) (x i)
          ∂multivariateGaussian 0 R := by
    apply hcenteredProduct f
    · exact fun i ↦ measurable_centeredTiltedHalfLine (w.s i)
    · exact fun i x ↦ centeredTiltedHalfLine_nonneg (w.s i) x
    · exact fun i ↦ isBounded_range_centeredTiltedHalfLine (w.s i)
    · exact fun i ↦ isLogConcave_centeredTiltedHalfLine (w.s i)
    · exact fun i ↦ integral_centeredTiltedHalfLine_pos (w.s i)
    · exact fun i ↦ integral_mul_centeredTiltedHalfLine (w.s i)
  have hreal :
      normalCDF c ^ m ≤
        Real.exp (-qform R w.a / 2) *
          ∫ x, ∏ i, centeredTiltedHalfLine (w.s i) (x i)
            ∂multivariateGaussian 0 R := by
    calc
      normalCDF c ^ m ≤
          Real.exp
              ((⟪w.a, w.a⟫_ℝ - ⟪w.a, matrixMul R w.a⟫_ℝ) / 2) *
            ∏ i, normalCDF (w.s i) := adaptiveValue_exp_bound w
      _ = Real.exp (-qform R w.a / 2) *
          (Real.exp (⟪w.a, w.a⟫_ℝ / 2) *
            ∏ i, normalCDF (w.s i)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        simp only [qform]
        ring
      _ = Real.exp (-qform R w.a / 2) *
          ∏ i, ∫ x, centeredTiltedHalfLine (w.s i) x
            ∂gaussianReal 0 1 := by
        rw [adaptiveProduct_mass_eq]
      _ ≤ Real.exp (-qform R w.a / 2) *
          ∫ x, ∏ i, centeredTiltedHalfLine (w.s i) (x i)
            ∂multivariateGaussian 0 R :=
        mul_le_mul_of_nonneg_left hproduct (Real.exp_nonneg _)
  rw [lowerOrthant_eq_adaptiveProduct R hpd.posSemidef c w,
    ← normalCDF_eq_measure_Iic,
    ← ENNReal.ofReal_pow (normalCDF_pos c).le]
  exact ENNReal.ofReal_le_ofReal hreal

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Orthant.PositiveDefinite =====
section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace WeakSimplex

/-- Positive-definite weak-simplex covariances satisfy the lower-orthant comparison. -/
theorem lowerOrthant_ge_iid_of_posDef
    {m : ℕ} (hm : 0 < m)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : IsWeakSimplexCov R)
    (hpd : R.PosDef)
    (c : ℝ) :
    (multivariateGaussian 0 R) (lowerOrthant c) ≥
      (gaussianReal 0 1) (Set.Iic c) ^ m := by
  exact lowerOrthant_ge_iid_of_posDef_of_centeredProduct hm R hR hpd c
    (centered_product_of_posDef R hpd hR.1.2)

end WeakSimplex

end
end


