-- Prove2me | solution 1 for GaussianBCSecondOrder.info_density_moments
-- status  : ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T16:49:58.384462+00:00
-- url     : https://prove2.me/submissions/5b72db4e-7b16-437b-8535-14f1ccb8d434

import Mathlib
import Definitions.hex_d8.hex_2d.Def_GaussianBCSecondOrder_Superposition

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace GaussianBCSecondOrder

namespace GC

/-! ### An explicit representation of centered bivariate Gaussian laws -/

/-- The plane `ℝ²` as a Euclidean space. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The covariance matrix of `(q G₀, c G₀ + s G₁)` for independent standard Gaussians. -/
noncomputable def M (q c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q ^ 2, c * q; c * q, c ^ 2 + s ^ 2]

theorem M_posSemidef (q c s : ℝ) : (M q c s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose]
  · simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (q * x 0 + c * x 1), sq_nonneg (s * x 1)]

/-- The law of two independent standard Gaussians. -/
noncomputable def G2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure G2 := by
  unfold G2
  infer_instance

/-- The linear map `(g₀, g₁) ↦ (q g₀, c g₀ + s g₁)`. -/
noncomputable def lin (q c s : ℝ) (g : Fin 2 → ℝ) : E2 :=
  WithLp.toLp 2 ![q * g 0, c * g 0 + s * g 1]

theorem measurable_lin (q c s : ℝ) : Measurable (lin q c s) := by
  unfold lin
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem rep (q c s : ℝ) : multivariateGaussian (0 : E2) (M q c s) = G2.map (lin q c s) := by
  have hm : Measurable (lin q c s) := measurable_lin q c s
  have : IsProbabilityMeasure (G2.map (lin q c s)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFun (E := E2)
  ext t
  rw [charFun_multivariateGaussian (M_posSemidef q c s), charFun_apply,
    integral_map hm.aemeasurable (by fun_prop)]
  have key : ∫ g, Complex.exp (↑(inner ℝ (lin q c s g) t) * Complex.I) ∂G2 =
      charFun (G2.map (WithLp.toLp 2)) (WithLp.toLp 2 ![q * t 0 + c * t 1, s * t 1]) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    ext g
    congr 2
    simp [lin, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [key]
  unfold G2
  rw [charFun_pi]
  simp [Fin.prod_univ_two, charFun_gaussianReal, M, dotProduct, Matrix.mulVec]
  rw [← Complex.exp_add]
  congr 1
  ring

end GC

namespace Mom

open GC

/-! ### Moments of the standard Gaussian -/

/-- The `k`-th moment of the standard Gaussian. -/
noncomputable def mom (k : ℕ) : ℝ := ∫ x, x ^ k ∂(gaussianReal 0 1)

theorem integrable_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (by simp)).integrable_norm_pow
      hk.ne'
    refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [norm_pow]

theorem hasDerivAt_F (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
  have hin : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t :=
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
  exact hin.exp.congr_deriv (by ring)

theorem hasDerivAt_cubic (c0 c1 c2 c3 t : ℝ) :
    HasDerivAt (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)
      (c1 + 2 * c2 * t + 3 * c3 * t ^ 2) t := by
  have := (((hasDerivAt_const t c0).fun_add ((hasDerivAt_id' t).const_mul c1)).fun_add
    ((hasDerivAt_pow 2 t).const_mul c2)).fun_add ((hasDerivAt_pow 3 t).const_mul c3)
  exact this.congr_deriv (by norm_num; ring)

theorem deriv_cubic_mul_F (c0 c1 c2 c3 : ℝ) :
    deriv (fun t : ℝ => (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t => ((c1 + 2 * c2 * t + 3 * c3 * t ^ 2) +
        t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)) * Real.exp (t ^ 2 / 2) := by
  funext t
  rw [((hasDerivAt_cubic c0 c1 c2 c3 t).fun_mul (hasDerivAt_F t)).deriv]
  ring

theorem mom_eq_iteratedDeriv (k : ℕ) :
    mom k = iteratedDeriv k (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) k
  rw [mgf_fun_id_gaussianReal] at h
  have e : (fun t : ℝ => Real.exp (0 * t + ((1 : NNReal) : ℝ) * t ^ 2 / 2)) =
      fun t => Real.exp (t ^ 2 / 2) := by
    funext t
    simp
  rw [e] at h
  rw [h]
  rfl

theorem F_eq : (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
    fun t => (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2) := by
  funext t
  ring

theorem d1 : deriv (fun t : ℝ => (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
    fun t => (0 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_cubic_mul_F]
  funext t
  ring

theorem d2 : deriv (fun t : ℝ => (0 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
    fun t => (1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_cubic_mul_F]
  funext t
  ring

theorem d3 : deriv (fun t : ℝ => (1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
    fun t => (0 + 3 * t + 0 * t ^ 2 + 1 * t ^ 3) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_cubic_mul_F]
  funext t
  ring

theorem d4 : deriv (fun t : ℝ => (0 + 3 * t + 0 * t ^ 2 + 1 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
    fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_cubic_mul_F]
  funext t
  ring

theorem mom_zero : mom 0 = 1 := by simp [mom]

theorem mom_one : mom 1 = 0 := by simp [mom]

theorem mom_two : mom 2 = 1 := by
  rw [mom_eq_iteratedDeriv, F_eq, show (2 : ℕ) = 0 + 1 + 1 from rfl]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, d1, d2]
  simp

theorem mom_three : mom 3 = 0 := by
  rw [mom_eq_iteratedDeriv, F_eq, show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, d1, d2, d3]
  simp

theorem mom_four : mom 4 = 3 := by
  rw [mom_eq_iteratedDeriv, F_eq, show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, d1, d2, d3, d4]
  simp

/-! ### Polynomial integrals against two independent standard Gaussians -/

theorem integrable_mono (i j : ℕ) : Integrable (fun g : Fin 2 → ℝ => g 0 ^ i * g 1 ^ j) G2 := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin 2 => gaussianReal 0 1)
    (f := fun (k : Fin 2) (x : ℝ) => x ^ (![i, j] k)) (fun k => integrable_pow _)
  simpa [G2, Fin.prod_univ_two] using h

theorem integral_mono (i j : ℕ) : ∫ g, g 0 ^ i * g 1 ^ j ∂G2 = mom i * mom j := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => gaussianReal 0 1)
    (fun (k : Fin 2) (x : ℝ) => x ^ (![i, j] k))
  simpa [G2, Fin.prod_univ_two, mom] using h

/-- A polynomial of degree at most four in each of two variables, given by its coefficients. -/
noncomputable def poly (co : Fin 5 → Fin 5 → ℝ) (g : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, co i j * (g 0 ^ (i : ℕ) * g 1 ^ (j : ℕ))

theorem integrable_poly (co : Fin 5 → Fin 5 → ℝ) : Integrable (poly co) G2 := by
  change Integrable (fun g : Fin 2 → ℝ =>
    ∑ i : Fin 5, ∑ j : Fin 5, co i j * (g 0 ^ (i : ℕ) * g 1 ^ (j : ℕ))) G2
  have h1 : ∀ i j : Fin 5, Integrable
      (fun g : Fin 2 → ℝ => co i j * (g 0 ^ (i : ℕ) * g 1 ^ (j : ℕ))) G2 :=
    fun i j => (integrable_mono _ _).const_mul _
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j

theorem integral_poly (co : Fin 5 → Fin 5 → ℝ) :
    ∫ g, poly co g ∂G2 = ∑ i : Fin 5, ∑ j : Fin 5, co i j * (mom i * mom j) := by
  have h1 : ∀ i j : Fin 5, Integrable
      (fun g : Fin 2 → ℝ => co i j * (g 0 ^ (i : ℕ) * g 1 ^ (j : ℕ))) G2 :=
    fun i j => (integrable_mono _ _).const_mul _
  unfold poly
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h1 i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h1 i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mono]

/-! ### Moments of a linear-plus-quadratic function of a Gaussian pair -/

/-- `a X + b X² + a' Y + b' Y²` with `X = q g₀`, `Y = c g₀ + s g₁`. -/
def hG (q c s a b a' b' : ℝ) (g : Fin 2 → ℝ) : ℝ :=
  a * (q * g 0) + b * (q * g 0) ^ 2 + a' * (c * g 0 + s * g 1) + b' * (c * g 0 + s * g 1) ^ 2

theorem hG_eq_poly (q c s a b a' b' : ℝ) :
    hG q c s a b a' b' = poly
      ![![0, a' * s, b' * s ^ 2, 0, 0],
      ![a * q + a' * c, 2 * b' * c * s, 0, 0, 0],
      ![b * q ^ 2 + b' * c ^ 2, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0]] := by
  funext g
  simp [hG, poly, Fin.sum_univ_five]
  ring

theorem hG_sq_eq_poly (q c s a b a' b' : ℝ) :
    (fun g => hG q c s a b a' b' g ^ 2) = poly
      ![![0, 0, a' ^ 2 * s ^ 2, 2 * a' * b' * s ^ 3, b' ^ 2 * s ^ 4],
      ![0, 2 * c * s * a' ^ 2 + 2 * a * a' * q * s, 2 * a * b' * q * s ^ 2 + 6 * a' * b' * c * s ^ 2, 4 * c * b' ^ 2 * s ^ 3, 0],
      ![a ^ 2 * q ^ 2 + a' ^ 2 * c ^ 2 + 2 * a * a' * c * q, 2 * a' * b * s * q ^ 2 + 6 * a' * b' * s * c ^ 2 + 4 * a * b' * c * q * s, 6 * b' ^ 2 * c ^ 2 * s ^ 2 + 2 * b * b' * q ^ 2 * s ^ 2, 0, 0],
      ![2 * a * b * q ^ 3 + 2 * a' * b' * c ^ 3 + 2 * a * b' * q * c ^ 2 + 2 * a' * b * c * q ^ 2, 4 * s * b' ^ 2 * c ^ 3 + 4 * b * b' * c * s * q ^ 2, 0, 0, 0],
      ![b ^ 2 * q ^ 4 + b' ^ 2 * c ^ 4 + 2 * b * b' * c ^ 2 * q ^ 2, 0, 0, 0, 0]] := by
  funext g
  simp [hG, poly, Fin.sum_univ_five]
  ring

theorem integral_hG (q c s a b a' b' : ℝ) :
    ∫ g, hG q c s a b a' b' g ∂G2 = b * q ^ 2 + b' * (c ^ 2 + s ^ 2) := by
  rw [hG_eq_poly, integral_poly]
  simp [Fin.sum_univ_five, mom_zero, mom_one, mom_two, mom_three, mom_four]
  ring

theorem integral_hG_sq (q c s a b a' b' : ℝ) :
    ∫ g, hG q c s a b a' b' g ^ 2 ∂G2 =
      (b * q ^ 2 + b' * (c ^ 2 + s ^ 2)) ^ 2 +
        (a ^ 2 * q ^ 2 + 2 * b ^ 2 * q ^ 4 + a' ^ 2 * (c ^ 2 + s ^ 2) +
          2 * b' ^ 2 * (c ^ 2 + s ^ 2) ^ 2 + 2 * a * a' * (c * q) + 4 * b * b' * (c * q) ^ 2) := by
  rw [hG_sq_eq_poly, integral_poly]
  simp [Fin.sum_univ_five, mom_zero, mom_one, mom_two, mom_three, mom_four]
  ring

/-- `a w₀ + b w₀² + a' w₁ + b' w₁²` as a function of a pair. -/
def H (a b a' b' : ℝ) (w : E2) : ℝ := a * w 0 + b * w 0 ^ 2 + a' * w 1 + b' * w 1 ^ 2

theorem H_lin (q c s a b a' b' : ℝ) (g : Fin 2 → ℝ) :
    H a b a' b' (lin q c s g) = hG q c s a b a' b' g := by
  simp [H, hG, lin]

theorem measurable_H (a b a' b' : ℝ) : Measurable (H a b a' b') := by
  unfold H
  fun_prop

/-- Mean and variance of `a X + b X² + a' Y + b' Y²` for `(X, Y) ∼ N(0, M q c s)`. -/
theorem pair_moments (q c s a b a' b' : ℝ) :
    MemLp (H a b a' b') 2 (multivariateGaussian (0 : E2) (M q c s)) ∧
    ∫ w, H a b a' b' w ∂(multivariateGaussian (0 : E2) (M q c s)) =
      b * q ^ 2 + b' * (c ^ 2 + s ^ 2) ∧
    variance (H a b a' b') (multivariateGaussian (0 : E2) (M q c s)) =
      a ^ 2 * q ^ 2 + 2 * b ^ 2 * q ^ 4 + a' ^ 2 * (c ^ 2 + s ^ 2) +
        2 * b' ^ 2 * (c ^ 2 + s ^ 2) ^ 2 + 2 * a * a' * (c * q) + 4 * b * b' * (c * q) ^ 2 := by
  have hm := measurable_H a b a' b'
  have hl := measurable_lin q c s
  have hint2 : Integrable (fun w => H a b a' b' w ^ 2)
      (multivariateGaussian (0 : E2) (M q c s)) := by
    rw [rep]
    refine (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable hl.aemeasurable).2 ?_
    have : (fun w => H a b a' b' w ^ 2) ∘ lin q c s = fun g => hG q c s a b a' b' g ^ 2 := by
      funext g
      simp [H_lin]
    rw [this, hG_sq_eq_poly]
    exact integrable_poly _
  have hL2 : MemLp (H a b a' b') 2 (multivariateGaussian (0 : E2) (M q c s)) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hint2
  have hE : ∫ w, H a b a' b' w ∂(multivariateGaussian (0 : E2) (M q c s)) =
      b * q ^ 2 + b' * (c ^ 2 + s ^ 2) := by
    rw [rep, integral_map hl.aemeasurable hm.aestronglyMeasurable]
    simp_rw [H_lin]
    exact integral_hG q c s a b a' b'
  have hE2 : ∫ w, H a b a' b' w ^ 2 ∂(multivariateGaussian (0 : E2) (M q c s)) =
      (b * q ^ 2 + b' * (c ^ 2 + s ^ 2)) ^ 2 +
        (a ^ 2 * q ^ 2 + 2 * b ^ 2 * q ^ 4 + a' ^ 2 * (c ^ 2 + s ^ 2) +
          2 * b' ^ 2 * (c ^ 2 + s ^ 2) ^ 2 + 2 * a * a' * (c * q) +
          4 * b * b' * (c * q) ^ 2) := by
    rw [rep, integral_map hl.aemeasurable (hm.pow_const 2).aestronglyMeasurable]
    simp_rw [H_lin]
    exact integral_hG_sq q c s a b a' b'
  refine ⟨hL2, hE, ?_⟩
  rw [variance_eq_sub hL2]
  change ∫ w, H a b a' b' w ^ 2 ∂(multivariateGaussian (0 : E2) (M q c s)) -
    (∫ w, H a b a' b' w ∂(multivariateGaussian (0 : E2) (M q c s))) ^ 2 = _
  rw [hE, hE2]
  ring

/-! ### The law of one noise pair -/

theorem noise_params (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (1 / √S₁) ^ 2 = 1 / S₁ ∧ ρ / √S₂ * (1 / √S₁) = ρ / √(S₁ * S₂) ∧
      (ρ / √S₂) ^ 2 + (√(1 - ρ ^ 2) / √S₂) ^ 2 = 1 / S₂ := by
  have h1 : 0 < √S₁ := Real.sqrt_pos.2 hS₁
  have h2 : 0 < √S₂ := Real.sqrt_pos.2 hS₂
  have h3 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, Real.sq_sqrt hS₁.le]
    simp
  · rw [Real.sqrt_mul hS₁.le]
    field_simp
  · rw [div_pow, div_pow, Real.sq_sqrt hS₂.le, Real.sq_sqrt h3]
    field_simp
    ring

theorem noiseCov_eq (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    noiseCov S₁ S₂ ρ = M (1 / √S₁) (ρ / √S₂) (√(1 - ρ ^ 2) / √S₂) := by
  obtain ⟨h1, h2, h3⟩ := noise_params S₁ S₂ ρ hS₁ hS₂ hρ
  unfold noiseCov M
  rw [h1, h2, h3]

/-- Mean and variance of `a Z₁ + b Z₁² + a' Z₂ + b' Z₂²` for one noise pair `(Z₁, Z₂)`. -/
theorem pairN (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (a b a' b' : ℝ) :
    MemLp (H a b a' b') 2 (multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) ∧
    ∫ w, H a b a' b' w ∂(multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) =
      b * (1 / S₁) + b' * (1 / S₂) ∧
    variance (H a b a' b') (multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) =
      1 / S₁ * a ^ 2 + 2 * b ^ 2 * (1 / S₁) ^ 2 + 1 / S₂ * a' ^ 2 + 2 * b' ^ 2 * (1 / S₂) ^ 2 +
        2 * (ρ / √(S₁ * S₂)) * (a * a') + 4 * b * b' * (ρ / √(S₁ * S₂)) ^ 2 := by
  obtain ⟨e1, e2, e3⟩ := noise_params S₁ S₂ ρ hS₁ hS₂ hρ
  have e4 : (1 / √S₁) ^ 4 = (1 / S₁) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e1]
  rw [noiseCov_eq S₁ S₂ ρ hS₁ hS₂ hρ]
  obtain ⟨h1, h2, h3⟩ := pair_moments (1 / √S₁) (ρ / √S₂) (√(1 - ρ ^ 2) / √S₂) a b a' b'
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, e1, e3]
  · rw [h3, e1, e4, e3, e2]
    ring

instance (S₁ S₂ ρ : ℝ) (n : ℕ) : IsProbabilityMeasure (noiseLaw S₁ S₂ ρ n) := by
  unfold noiseLaw
  infer_instance

/-! ### Sums over independent noise pairs -/

/-- Mean and variance of `∑ᵢ (aᵢ Z₁ᵢ + b Z₁ᵢ² + a'ᵢ Z₂ᵢ + b' Z₂ᵢ²)` under the noise law. -/
theorem sum_moments (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (a a' : Fin n → ℝ) (b b' : ℝ) :
    MemLp (fun z : Fin n → E2 => ∑ i, H (a i) b (a' i) b' (z i)) 2 (noiseLaw S₁ S₂ ρ n) ∧
    ∫ z, ∑ i, H (a i) b (a' i) b' (z i) ∂(noiseLaw S₁ S₂ ρ n) =
      n * (b * (1 / S₁) + b' * (1 / S₂)) ∧
    variance (fun z : Fin n → E2 => ∑ i, H (a i) b (a' i) b' (z i)) (noiseLaw S₁ S₂ ρ n) =
      1 / S₁ * ∑ i, a i ^ 2 + n * (2 * b ^ 2 * (1 / S₁) ^ 2) + 1 / S₂ * ∑ i, a' i ^ 2 +
        n * (2 * b' ^ 2 * (1 / S₂) ^ 2) + 2 * (ρ / √(S₁ * S₂)) * ∑ i, a i * a' i +
        n * (4 * b * b' * (ρ / √(S₁ * S₂)) ^ 2) := by
  have hp := fun i => pairN S₁ S₂ ρ hS₁ hS₂ hρ (a i) b (a' i) b'
  have hmem : ∀ i, MemLp (fun z : Fin n → E2 => H (a i) b (a' i) b' (z i)) 2
      (noiseLaw S₁ S₂ ρ n) := fun i =>
    (hp i).1.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n =>
        multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) i)
  refine ⟨memLp_finsetSum _ fun i _ => hmem i, ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hmem i).integrable one_le_two)]
    have hi : ∀ i, ∫ z, H (a i) b (a' i) b' (z i) ∂(noiseLaw S₁ S₂ ρ n) =
        b * (1 / S₁) + b' * (1 / S₂) := fun i => by
      unfold noiseLaw
      rw [integral_comp_eval
        (μ := fun _ : Fin n => multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) (i := i)
        (f := H (a i) b (a' i) b') (measurable_H _ _ _ _).aestronglyMeasurable]
      exact (hp i).2.1
    simp [hi]
    ring
  · have hv := variance_sum_pi
      (μ := fun _ : Fin n => multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ))
      (X := fun i w => H (a i) b (a' i) b' w) (fun i => (hp i).1)
    have hfun : (∑ i, fun ω : Fin n → E2 => H (a i) b (a' i) b' (ω i)) =
        fun z => ∑ i, H (a i) b (a' i) b' (z i) := by
      funext z
      simp [Finset.sum_apply]
    rw [hfun] at hv
    unfold noiseLaw
    rw [hv]
    simp_rw [fun i => (hp i).2.2]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-! ### Norms and inner products as coordinate sums -/

section coords

variable {n : ℕ}

theorem norm_expand (w : EuclideanSpace ℝ (Fin n)) (j : Fin 2) (z : Fin n → E2) :
    ‖w + noiseVec j z‖ ^ 2 = ‖w‖ ^ 2 + ∑ i, (2 * w i * z i j + z i j ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [noiseVec]
  ring

theorem norm_noise (j : Fin 2) (z : Fin n → E2) : ‖noiseVec j z‖ ^ 2 = ∑ i, z i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem inner_eq_sum (u v : EuclideanSpace ℝ (Fin n)) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

theorem sum_sq_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (c * v i) ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_sq_comb (p r : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (p * u i + r * v i) ^ 2 =
      p ^ 2 * ‖u‖ ^ 2 + 2 * p * r * inner ℝ u v + r ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, inner_eq_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mul_comb (c p r : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, c * v i * (p * u i + r * v i) = c * p * inner ℝ u v + c * r * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, inner_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The information densities as constants plus coordinate sums -/

theorem info₁_eq (S₁ α : ℝ) (u v : EuclideanSpace ℝ (Fin n)) (z : Fin n → E2) :
    info₁ S₁ α u v z =
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α)) +
        ∑ i, H (1 / GaussianBCSecondOrder.condVar S₁ α * v i)
          (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁))) 0 0 (z i) := by
  unfold info₁ logGaussianDensity
  rw [show u + v + noiseVec 0 z - (u + v) = noiseVec 0 z by abel,
    show u + v + noiseVec 0 z - u = v + noiseVec 0 z by abel, norm_expand, norm_noise]
  have hsum : ∑ i, H (1 / GaussianBCSecondOrder.condVar S₁ α * v i)
      (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁))) 0 0 (z i) =
      (∑ i, (2 * v i * z i 0 + z i 0 ^ 2)) / (2 * GaussianBCSecondOrder.condVar S₁ α) -
        (∑ i, z i 0 ^ 2) / (2 * (1 / S₁)) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [H]
    ring
  rw [hsum]
  ring

/-- Common form of `ι₀` (receiver 1) and `ι₂` (receiver 2). -/
theorem infoX_eq (sv T : ℝ) (j : Fin 2) (u v : EuclideanSpace ℝ (Fin n)) (z : Fin n → E2) :
    logGaussianDensity n (sv) (u + v + noiseVec j z - u) -
        logGaussianDensity n T (u + v + noiseVec j z) =
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * sv) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * T) -
          ‖v‖ ^ 2 / (2 * sv) + ‖u + v‖ ^ 2 / (2 * T)) +
        ∑ i, ((1 / T * u i +
              (1 / T - 1 / sv) * v i) * z i j +
            (1 / (2 * T) - 1 / (2 * sv)) * z i j ^ 2) := by
  unfold logGaussianDensity
  rw [show u + v + noiseVec j z - u = v + noiseVec j z by abel, norm_expand v, norm_expand (u + v)]
  have hsum : ∑ i, ((1 / T * u i +
              (1 / T - 1 / sv) * v i) * z i j +
            (1 / (2 * T) - 1 / (2 * sv)) * z i j ^ 2) =
      (∑ i, (2 * (u + v) i * z i j + z i j ^ 2)) / (2 * T) -
        (∑ i, (2 * v i * z i j + z i j ^ 2)) / (2 * sv) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.add_apply]
    ring
  rw [hsum]
  ring

end coords

/-! ### Scalar identities -/

theorem alg_mean1 (S α N : ℝ) (hS : 0 < S) (hα : 0 < α) :
    N * α / (2 * (α + 1 / S)) + N * ((1 / (2 * (α + 1 / S)) - 1 / (2 * (1 / S))) * (1 / S)) = 0 := by
  have h : α + 1 / S ≠ 0 := by positivity
  field_simp
  ring

theorem alg_meanX (S α N : ℝ) (hS : 0 < S) (hα : 0 < α) :
    -(N * α / (2 * (α + 1 / S))) + N / (2 * (1 + 1 / S)) +
      N * ((1 / (2 * (1 + 1 / S)) - 1 / (2 * (α + 1 / S))) * (1 / S)) = 0 := by
  have h : α + 1 / S ≠ 0 := by positivity
  have h' : 1 + 1 / S ≠ 0 := by positivity
  field_simp
  ring

theorem alg_var1 (S α N : ℝ) (hS : 0 < S) (hα : 0 < α) :
    1 / S * ((1 / (α + 1 / S)) ^ 2 * (N * α)) +
        N * (2 * (1 / (2 * (α + 1 / S)) - 1 / (2 * (1 / S))) ^ 2 * (1 / S) ^ 2) =
      N * dispersion (α * S) := by
  have h : α + 1 / S ≠ 0 := by positivity
  have h2 : α * S + 1 ≠ 0 := by positivity
  unfold dispersion
  field_simp
  ring

theorem alg_varX (S α N : ℝ) (hS : 0 < S) (hα : 0 < α) :
    1 / S * ((1 / (1 + 1 / S)) ^ 2 * (N * (1 - α)) +
          2 * (1 / (1 + 1 / S)) * (1 / (1 + 1 / S) - 1 / (α + 1 / S)) * 0 +
          (1 / (1 + 1 / S) - 1 / (α + 1 / S)) ^ 2 * (N * α)) +
        N * (2 * (1 / (2 * (1 + 1 / S)) - 1 / (2 * (α + 1 / S))) ^ 2 * (1 / S) ^ 2) =
      N * (dispersion S + dispersion (α * S) - 2 * crossDispersion (α * S) S) := by
  have h : α + 1 / S ≠ 0 := by positivity
  have h' : 1 + 1 / S ≠ 0 := by positivity
  have h2 : α * S + 1 ≠ 0 := by positivity
  have h3 : S + 1 ≠ 0 := by positivity
  unfold dispersion crossDispersion
  field_simp
  ring

theorem log_s (S α : ℝ) (hS : 0 < S) (hα : 0 < α) :
    Real.log (2 * Real.pi * (α + 1 / S)) =
      Real.log (2 * Real.pi) + Real.log (1 + α * S) - Real.log S := by
  have h : α + 1 / S = (1 + α * S) / S := by
    field_simp
    ring
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [h, Real.log_mul hp.ne' (by positivity), Real.log_div (by positivity) hS.ne']
  ring

theorem log_T (S : ℝ) (hS : 0 < S) :
    Real.log (2 * Real.pi * (1 + 1 / S)) =
      Real.log (2 * Real.pi) + Real.log (1 + S) - Real.log S := by
  have h : 1 + 1 / S = (1 + S) / S := by
    field_simp
    ring
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [h, Real.log_mul hp.ne' (by positivity), Real.log_div (by positivity) hS.ne']
  ring

theorem log_inv (S : ℝ) (hS : 0 < S) :
    Real.log (2 * Real.pi * (1 / S)) = Real.log (2 * Real.pi) - Real.log S := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_mul hp.ne' (by positivity), one_div, Real.log_inv]
  ring

/-! ### Constants plus coordinate sums -/

theorem const_sum (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (K : ℝ) (a a' : Fin n → ℝ) (b b' : ℝ) :
    MemLp (fun z : Fin n → E2 => K + ∑ i, H (a i) b (a' i) b' (z i)) 2 (noiseLaw S₁ S₂ ρ n) ∧
    ∫ z, (K + ∑ i, H (a i) b (a' i) b' (z i)) ∂(noiseLaw S₁ S₂ ρ n) =
      K + n * (b * (1 / S₁) + b' * (1 / S₂)) ∧
    variance (fun z : Fin n → E2 => K + ∑ i, H (a i) b (a' i) b' (z i)) (noiseLaw S₁ S₂ ρ n) =
      1 / S₁ * ∑ i, a i ^ 2 + n * (2 * b ^ 2 * (1 / S₁) ^ 2) + 1 / S₂ * ∑ i, a' i ^ 2 +
        n * (2 * b' ^ 2 * (1 / S₂) ^ 2) + 2 * (ρ / √(S₁ * S₂)) * ∑ i, a i * a' i +
        n * (4 * b * b' * (ρ / √(S₁ * S₂)) ^ 2) := by
  obtain ⟨hm, hE, hV⟩ := sum_moments S₁ S₂ ρ hS₁ hS₂ hρ n a a' b b'
  refine ⟨(memLp_const K).add hm, ?_, ?_⟩
  · rw [integral_add (integrable_const _) (hm.integrable one_le_two), hE]
    simp
  · rw [variance_const_add hm.aestronglyMeasurable K, hV]

theorem const_sum0 (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (K : ℝ) (a : Fin n → ℝ) (b : ℝ) :
    MemLp (fun z : Fin n → E2 => K + ∑ i, H (a i) b 0 0 (z i)) 2 (noiseLaw S₁ S₂ ρ n) ∧
    ∫ z, (K + ∑ i, H (a i) b 0 0 (z i)) ∂(noiseLaw S₁ S₂ ρ n) = K + n * (b * (1 / S₁)) ∧
    variance (fun z : Fin n → E2 => K + ∑ i, H (a i) b 0 0 (z i)) (noiseLaw S₁ S₂ ρ n) =
      1 / S₁ * ∑ i, a i ^ 2 + n * (2 * b ^ 2 * (1 / S₁) ^ 2) := by
  obtain ⟨hm, hE, hV⟩ := const_sum S₁ S₂ ρ hS₁ hS₂ hρ n K a (fun _ => 0) b 0
  refine ⟨hm, ?_, ?_⟩
  · rw [hE]
    ring
  · rw [hV]
    simp

theorem const_sum1 (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (K : ℝ) (a : Fin n → ℝ) (b : ℝ) :
    MemLp (fun z : Fin n → E2 => K + ∑ i, H 0 0 (a i) b (z i)) 2 (noiseLaw S₁ S₂ ρ n) ∧
    ∫ z, (K + ∑ i, H 0 0 (a i) b (z i)) ∂(noiseLaw S₁ S₂ ρ n) = K + n * (b * (1 / S₂)) ∧
    variance (fun z : Fin n → E2 => K + ∑ i, H 0 0 (a i) b (z i)) (noiseLaw S₁ S₂ ρ n) =
      1 / S₂ * ∑ i, a i ^ 2 + n * (2 * b ^ 2 * (1 / S₂) ^ 2) := by
  obtain ⟨hm, hE, hV⟩ := const_sum S₁ S₂ ρ hS₁ hS₂ hρ n K (fun _ => 0) a 0 b
  refine ⟨hm, ?_, ?_⟩
  · rw [hE]
    ring
  · rw [hV]
    simp

/-! ### Further scalar identities -/

theorem log_C2 (S α : ℝ) (hS : 0 < S) (hα : 0 < α) :
    Real.log (1 + (1 - α) * S / (1 + α * S)) = Real.log (1 + S) - Real.log (1 + α * S) := by
  have h1 : (0 : ℝ) < 1 + α * S := by positivity
  have h : 1 + (1 - α) * S / (1 + α * S) = (1 + S) / (1 + α * S) := by
    field_simp
    ring
  rw [h, Real.log_div (by positivity) h1.ne']

theorem alg_cov (S₁ S₂ α ρ N : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hα : 0 < α) :
    ρ / √(S₁ * S₂) * (1 / (α + 1 / S₁) * (1 / (1 + 1 / S₂)) * 0 +
          1 / (α + 1 / S₁) * (1 / (1 + 1 / S₂) - 1 / (α + 1 / S₂)) * (N * α)) +
        N * (2 * (1 / (2 * (α + 1 / S₁)) - 1 / (2 * (1 / S₁))) *
          (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * (α + 1 / S₂))) * (ρ / √(S₁ * S₂)) ^ 2) =
      N * V₁₂ S₁ S₂ α ρ := by
  have hr : 0 < √(S₁ * S₂) := Real.sqrt_pos.2 (by positivity)
  have hr2 : √(S₁ * S₂) ^ 2 = S₁ * S₂ := Real.sq_sqrt (by positivity)
  have hsq : √(S₂ / S₁) = S₂ / √(S₁ * S₂) := by
    refine eq_div_of_mul_eq hr.ne' ?_
    rw [← Real.sqrt_mul (by positivity)]
    have : S₂ / S₁ * (S₁ * S₂) = S₂ ^ 2 := by
      field_simp
    rw [this]
    exact Real.sqrt_sq hS₂.le
  have hk2 : (ρ / √(S₁ * S₂)) ^ 2 = ρ ^ 2 / (S₁ * S₂) := by rw [div_pow, hr2]
  have d1 : α + 1 / S₁ ≠ 0 := by positivity
  have d2 : α + 1 / S₂ ≠ 0 := by positivity
  have d3 : 1 + 1 / S₂ ≠ 0 := by positivity
  have d4 : α * S₁ + 1 ≠ 0 := by positivity
  have d5 : α * S₂ + 1 ≠ 0 := by positivity
  have d6 : S₂ + 1 ≠ 0 := by positivity
  have I1 : 1 / (α + 1 / S₁) * (1 / (1 + 1 / S₂) - 1 / (α + 1 / S₂)) * (N * α) =
      -2 * S₂ * N * (α * S₁ * (α * S₂ + 2) / (2 * (α * S₁ + 1) * (α * S₂ + 1)) -
        α * S₁ * (S₂ + 2) / (2 * (α * S₁ + 1) * (S₂ + 1))) := by
    field_simp
    ring
  have I2 : N * (2 * (1 / (2 * (α + 1 / S₁)) - 1 / (2 * (1 / S₁))) *
        (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * (α + 1 / S₂)))) / (S₁ * S₂) =
      N * (α * S₁ * (α * S₂ + 2) / (2 * (α * S₁ + 1) * (α * S₂ + 1)) -
        α * S₁ * (S₂ + 2) / (2 * (α * S₁ + 1) * (S₂ + 1))) := by
    field_simp
    ring
  unfold V₁₂ crossDispersion
  rw [hsq, hk2]
  linear_combination (ρ / √(S₁ * S₂)) * I1 + ρ ^ 2 * I2

/-! ### The moment identities (55)–(56) -/

theorem moments (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v →
        (∫ z, info₀ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₀ S₁ α ∧
          variance (info₀ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₀ S₁ α) ∧
        (∫ z, info₁ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₁ S₁ α ∧
          variance (info₁ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₁ S₁ α) ∧
        (∫ z, info₂ S₂ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₂ S₂ α ∧
          variance (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₂ S₂ α) ∧
        covariance (info₁ S₁ α u v) (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) =
          n * V₁₂ S₁ S₂ α ρ := by
  intro n _ α hα ρ hρ u v huv
  obtain ⟨hu, hv, huv0⟩ := huv
  have hS₁ : 0 < S₁ := hS₂.trans hS
  have hα0 : 0 < α := hα.1
  have huvn : ‖u + v‖ ^ 2 = n := by
    rw [norm_add_sq_real, hu, hv, huv0]
    ring
  -- `ι₀`
  have e0 : info₀ S₁ α u v = fun z =>
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₁)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₁))) +
        ∑ i, H (1 / (1 + 1 / S₁) * u i +
              (1 / (1 + 1 / S₁) - 1 / GaussianBCSecondOrder.condVar S₁ α) * v i)
            (1 / (2 * (1 + 1 / S₁)) - 1 / (2 * GaussianBCSecondOrder.condVar S₁ α)) 0 0 (z i) := by
    funext z
    unfold info₀
    rw [infoX_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [H]
  -- `ι₂`
  have e2 : info₂ S₂ α u v = fun z =>
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₂ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₂)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₂ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₂))) +
        ∑ i, H 0 0 (1 / (1 + 1 / S₂) * u i +
              (1 / (1 + 1 / S₂) - 1 / GaussianBCSecondOrder.condVar S₂ α) * v i)
            (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * GaussianBCSecondOrder.condVar S₂ α)) (z i) := by
    funext z
    unfold info₂
    rw [infoX_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [H]
  -- `ι₁`
  have e1 : info₁ S₁ α u v = fun z =>
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α)) +
        ∑ i, H (1 / GaussianBCSecondOrder.condVar S₁ α * v i)
          (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁))) 0 0 (z i) := by
    funext z
    exact info₁_eq S₁ α u v z
  obtain ⟨m0, Em0, W0⟩ := const_sum0 S₁ S₂ ρ hS₁ hS₂ hρ n
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₁)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₁)))
    (fun i => 1 / (1 + 1 / S₁) * u i +
              (1 / (1 + 1 / S₁) - 1 / GaussianBCSecondOrder.condVar S₁ α) * v i)
    (1 / (2 * (1 + 1 / S₁)) - 1 / (2 * GaussianBCSecondOrder.condVar S₁ α))
  obtain ⟨m2, Em2, W2⟩ := const_sum1 S₁ S₂ ρ hS₁ hS₂ hρ n
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₂ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₂)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₂ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₂)))
    (fun i => 1 / (1 + 1 / S₂) * u i +
              (1 / (1 + 1 / S₂) - 1 / GaussianBCSecondOrder.condVar S₂ α) * v i)
    (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * GaussianBCSecondOrder.condVar S₂ α))
  obtain ⟨m1, Em1, W1⟩ := const_sum0 S₁ S₂ ρ hS₁ hS₂ hρ n
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α))
    (fun i => 1 / GaussianBCSecondOrder.condVar S₁ α * v i)
    (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁)))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [e0]
    refine Em0.trans ?_
    unfold C₀ capacity GaussianBCSecondOrder.condVar
    rw [hv, huvn, log_s S₁ α hS₁ hα0, log_T S₁ hS₁]
    linear_combination alg_meanX S₁ α n hS₁ hα0
  · rw [e0]
    refine W0.trans ?_
    rw [sum_sq_comb, hu, hv, huv0]
    unfold V₀ GaussianBCSecondOrder.condVar
    exact alg_varX S₁ α n hS₁ hα0
  · rw [e1]
    refine Em1.trans ?_
    unfold C₁ capacity GaussianBCSecondOrder.condVar
    rw [hv, log_s S₁ α hS₁ hα0, log_inv S₁ hS₁]
    linear_combination alg_mean1 S₁ α n hS₁ hα0
  · rw [e1]
    refine W1.trans ?_
    rw [sum_sq_smul, hv]
    unfold V₁ GaussianBCSecondOrder.condVar
    exact alg_var1 S₁ α n hS₁ hα0
  · rw [e2]
    refine Em2.trans ?_
    unfold C₂ capacity GaussianBCSecondOrder.condVar
    rw [hv, huvn, log_s S₂ α hS₂ hα0, log_T S₂ hS₂, log_C2 S₂ α hS₂ hα0]
    linear_combination alg_meanX S₂ α n hS₂ hα0
  · rw [e2]
    refine W2.trans ?_
    rw [sum_sq_comb, hu, hv, huv0]
    unfold V₂ GaussianBCSecondOrder.condVar
    exact alg_varX S₂ α n hS₂ hα0
  · rw [e1, e2]
    obtain ⟨_, _, W12⟩ := const_sum S₁ S₂ ρ hS₁ hS₂ hρ n
      ((-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α)) +
        (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₂ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₂)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₂ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₂))))
      (fun i => 1 / GaussianBCSecondOrder.condVar S₁ α * v i)
      (fun i => 1 / (1 + 1 / S₂) * u i +
              (1 / (1 + 1 / S₂) - 1 / GaussianBCSecondOrder.condVar S₂ α) * v i)
      (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁)))
      (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * GaussianBCSecondOrder.condVar S₂ α))
    have hadd := variance_fun_add m1 m2
    have hfun : ∀ (K K' : ℝ) (a a' : Fin n → ℝ) (b b' : ℝ),
        (fun z : Fin n → E2 => (K + ∑ i, H (a i) b 0 0 (z i)) +
          (K' + ∑ i, H 0 0 (a' i) b' (z i))) =
        fun z => (K + K') + ∑ i, H (a i) b (a' i) b' (z i) := by
      intro K K' a a' b b'
      funext z
      have : ∑ i, H (a i) b (a' i) b' (z i) =
          ∑ i, H (a i) b 0 0 (z i) + ∑ i, H 0 0 (a' i) b' (z i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [H]
        ring
      rw [this]
      ring
    rw [hfun, W12, W1, W2, sum_mul_comb, sum_sq_smul, sum_sq_comb, hu, hv, huv0] at hadd
    have halg := alg_cov S₁ S₂ α ρ n hS₁ hS₂ hα0
    unfold GaussianBCSecondOrder.condVar at hadd
    rw [hv]
    unfold GaussianBCSecondOrder.condVar
    linarith

end Mom

end GaussianBCSecondOrder

open GaussianBCSecondOrder GaussianBCSecondOrder.Mom

theorem solution (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v →
        (∫ z, info₀ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₀ S₁ α ∧
          variance (info₀ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₀ S₁ α) ∧
        (∫ z, info₁ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₁ S₁ α ∧
          variance (info₁ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₁ S₁ α) ∧
        (∫ z, info₂ S₂ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₂ S₂ α ∧
          variance (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₂ S₂ α) ∧
        covariance (info₁ S₁ α u v) (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) =
          n * V₁₂ S₁ S₂ α ρ :=
  moments S₁ S₂ hS₂ hS
