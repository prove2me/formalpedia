-- Prove2me | solution 1 for BosonicResources.lemma_1_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T07:45:26.217132+00:00
-- url     : https://prove2.me/submissions/500f8c22-c6cc-48ba-a246-9dfd2e33f4c8

import Mathlib
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Theorems.hex_e5.hex_ad.Thm_BosonicLearn_vacuum_isGaussianState
import Theorems.hex_0f.hex_fe.Thm_BosonicLearn_fugacity_isGaussianState
import Theorems.hex_ef.hex_96.Thm_BosonicLearn_state_ext_characteristic
import Theorems.hex_54.hex_29.Thm_BosonicLearn_gammaFock_one_photon
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open MarkovChainCLT (tvDist)
open scoped ENNReal Matrix

open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion)
open QAlgorithms.RealRegisters (Hilbert)
open scoped NNReal

noncomputable section

/-!
# Sharpness of Lemma 1: vacuum versus a near-vacuum thermal state

`ρ₀` is the vacuum (covariance `½ I`), `ρ₁` the thermal state with covariance `½ (1 + ε/n) I`.

* **Part 2 (quantum).** Both states are identified through their characteristic functions: `ρ₀ = |0⟩⟨0|` and
  `ρ₁ = det(1 − R) Γ(R)` with `R = r·1`, `r = x/(2 + x)`, `x = ε/n`. The two-outcome test "vacuum / not vacuum"
  gives `½‖ρ₀ − ρ₁‖₁ ≥ ⟨0|ρ₀|0⟩ − ⟨0|ρ₁|0⟩ = 1 − (1 + x/2)^{-n} ≥ ε/4`.
* **Part 1 (classical).** `N(0, cI)` is a product of one-dimensional Gaussians, so `P = N(0, ½I)` has the explicit
  product density `g` with respect to `Q = N(0, ½(1+x)I)`, and `∫ g² dQ = ((1+x)²/(1+2x))ⁿ ≤ 1 + 4ε²/n`. The
  χ² bound `|P(A) − Q(A)| ≤ ½ √(∫ g² dQ − 1)` then gives `TV ≤ ε/√n`.
* **Part 3** is the combination of the two.
-/

/-! ### Part 2: the vacuum test -/

/-- Finite partial sums of `|l u|²` are bounded by `‖l‖²`. -/
private lemma lp_sum_sq_le' {I : Type} (l : Hilbert I) (G : Finset I) :
    ∑ u ∈ G, ‖l u‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) l G
  simpa using h

/-- The diagonal of a trace-class array is bounded in `ℓ¹` by the weight of any nuclear expansion
`X = ∑ₖ |Lₖ⟩⟨Rₖ|`: `∑_w |X_ww| ≤ ∑ₖ ∑_w |Lₖ(w)||Rₖ(w)| ≤ ∑ₖ ‖Lₖ‖‖Rₖ‖` (Cauchy–Schwarz). -/
private lemma diag_bound {I : Type} (X : Matrix I I ℂ) (e : NuclearExpansion X) (s : Finset I) :
    ∑ w ∈ s, ‖X w w‖ ≤ ∑' k, ‖e.left k‖ * ‖e.right k‖ := by
  have hle : ∀ k w, ‖e.left k w‖ * ‖e.right k w‖ ≤ ‖e.left k‖ * ‖e.right k‖ := fun k w =>
    mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _)
      (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _) (norm_nonneg _)
  have hs : ∀ w, Summable (fun k => ‖e.left k w‖ * ‖e.right k w‖) := fun w =>
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => hle k w) e.summable
  have hcs : ∀ k, ∑ w ∈ s, ‖e.left k w‖ * ‖e.right k w‖ ≤ ‖e.left k‖ * ‖e.right k‖ := by
    intro k
    calc ∑ w ∈ s, ‖e.left k w‖ * ‖e.right k w‖
        ≤ √(∑ w ∈ s, ‖e.left k w‖ ^ 2) * √(∑ w ∈ s, ‖e.right k w‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ √(‖e.left k‖ ^ 2) * √(‖e.right k‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (lp_sum_sq_le' _ s)) (Real.sqrt_le_sqrt (lp_sum_sq_le' _ s))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖e.left k‖ * ‖e.right k‖ := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc ∑ w ∈ s, ‖X w w‖
      ≤ ∑ w ∈ s, ∑' k, ‖e.left k w‖ * ‖e.right k w‖ := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [e.coefficients w w]
        refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
        · simpa using hs w
        · simp
    _ = ∑' k, ∑ w ∈ s, ‖e.left k w‖ * ‖e.right k w‖ :=
        (Summable.tsum_finsetSum fun w _ => hs w).symm
    _ ≤ ∑' k, ‖e.left k‖ * ‖e.right k‖ :=
        Summable.tsum_le_tsum hcs (summable_sum fun w _ => hs w) e.summable

/-- **Vacuum test.** For two density arrays, twice the difference of a fixed diagonal entry is a lower
bound for the trace norm of the difference: with the signs `s_{i₀} = 1`, `s_w = −1` (`w ≠ i₀`) and
`f_w = Re (ρ − σ)_ww`, `∑_w f_w = 1 − 1 = 0`, so `2 f_{i₀} = ∑_w s_w f_w ≤ ∑_w |f_w| ≤ ‖ρ − σ‖₁`. -/
private lemma traceSize_ge_two_diag {I : Type} (ρ σ : Matrix I I ℂ) (hρ : IsDensity ρ)
    (hσ : IsDensity σ) (i0 : I) :
    ENNReal.ofReal (2 * ((ρ i0 i0).re - (σ i0 i0).re)) ≤ traceSize (ρ - σ) := by
  classical
  refine le_iInf fun e => ENNReal.ofReal_le_ofReal ?_
  set f : I → ℝ := fun w => ((ρ - σ) w w).re with hf
  have hfsum : HasSum f 0 := by
    have h1 := hρ.2.2.1.hasSum
    have h2 := hσ.2.2.1.hasSum
    rw [hρ.2.2.2] at h1
    rw [hσ.2.2.2] at h2
    have h3 := h1.sub h2
    rw [sub_self] at h3
    refine h3.congr_fun fun w => ?_
    simp [hf]
  have hb : ∀ s : Finset I, ∑ w ∈ s, |f w| ≤ ∑' k, ‖e.left k‖ * ‖e.right k‖ := by
    intro s
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (diag_bound _ e s)
    exact Complex.abs_re_le_norm _
  have habs : Summable (fun w => |f w|) := summable_of_sum_le (fun _ => abs_nonneg _) hb
  have habs_le : ∑' w, |f w| ≤ ∑' k, ‖e.left k‖ * ‖e.right k‖ := habs.tsum_le_of_sum_le hb
  -- the signed sum
  have hsingle : HasSum (fun w => if w = i0 then 2 * f i0 else 0) (2 * f i0) :=
    hasSum_ite_eq i0 (2 * f i0)
  have hg : HasSum (fun w => (if w = i0 then 2 * f i0 else 0) - f w) (2 * f i0 - 0) :=
    hsingle.sub hfsum
  rw [sub_zero] at hg
  have hle : ∀ w, (if w = i0 then 2 * f i0 else 0) - f w ≤ |f w| := by
    intro w
    by_cases hw : w = i0
    · subst hw
      rw [if_pos rfl]
      have := le_abs_self (f w)
      linarith
    · rw [if_neg hw]
      have := neg_abs_le (f w)
      linarith
  have h2 : 2 * f i0 ≤ ∑' w, |f w| := hasSum_le hle hg habs.hasSum
  have h3 : f i0 = (ρ i0 i0).re - (σ i0 i0).re := by simp [hf]
  rw [← h3]
  exact h2.trans habs_le

/-! ### Part 2: identification of the two states -/

open scoped ComplexOrder in
/-- The scalar fugacity matrix `r • 1`, `r ≥ 0`, is positive semidefinite. -/
private lemma smul_one_posSemidef {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) :
    ((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hr0)

private lemma one_sub_smul_one {n : ℕ} (r : ℝ) :
    (1 - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = ((1 - r : ℝ) : ℂ) • 1 := by
  rw [Complex.ofReal_sub, sub_smul]
  simp

open scoped ComplexOrder in
/-- `1 − r • 1 = (1 − r) • 1` is positive definite for `r < 1`. -/
private lemma one_sub_smul_one_posDef {n : ℕ} (r : ℝ) (hr1 : r < 1) :
    (1 - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  rw [one_sub_smul_one]
  exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by linarith))

/-- `C = (1 + R)(1 − R)⁻¹` for the scalar fugacity matrix `R = r • 1`. -/
private lemma thermal_C {n : ℕ} (r : ℝ) (hr1 : r < 1) :
    (1 + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * (1 - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (((1 + r) / (1 - r) : ℝ) : ℂ) • 1 := by
  have hne : ((1 - r : ℝ) : ℂ) ≠ 0 := by
    have : (1 - r : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hinv : (1 - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = (((1 - r : ℝ) : ℂ)⁻¹) • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [one_sub_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ hne, one_smul]
  rw [hinv, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, ← add_smul]
  congr 1
  push_cast at hne ⊢
  field_simp

/-- The covariance matrix `½ [[Re C, −Im C], [Im C, Re C]]` of the thermal state with fugacity `r` is
`½ (1 + r)/(1 − r) • 1`. -/
private lemma thermal_cov {n : ℕ} (r : ℝ) (hr1 : r < 1) :
    (1 / 2 : ℝ) • Matrix.fromBlocks
        (((1 + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (1 - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).map Complex.re)
        (-(((1 + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (1 - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).map Complex.im))
        (((1 + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (1 - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).map Complex.im)
        (((1 + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (1 - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).map Complex.re) =
      (1 / 2 * ((1 + r) / (1 - r)) : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  rw [thermal_C r hr1]
  generalize (1 + r) / (1 - r) = c
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    by_cases hab : a = b <;>
    simp [hab]

/-- The vacuum population of the thermal state is `(1 − r)ⁿ = (1 + x/2)^{-n}` with `x = ε/n`,
`r = x/(2 + x)`; by Bernoulli `(1 + x/2)ⁿ ≥ 1 + ε/2`, and `1 − 1/(1 + ε/2) ≥ ε/4`. -/
private lemma vac_overlap_bound (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ε / 4 ≤ 1 - (1 - (ε / n) / (2 + ε / n)) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set x := ε / n with hx
  have hx0 : 0 < x := by positivity
  have h1 : 1 - x / (2 + x) = (1 + x / 2)⁻¹ := by
    field_simp
    ring
  rw [h1, inv_pow]
  have h2 : 1 + ε / 2 ≤ (1 + x / 2) ^ n := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ x / 2 by linarith) n
    have e : (n : ℝ) * (x / 2) = ε / 2 := by
      rw [hx]
      field_simp
    linarith
  have h3 : ((1 + x / 2) ^ n)⁻¹ ≤ (1 + ε / 2)⁻¹ := inv_anti₀ (by positivity) h2
  have h4 : (1 + ε / 2)⁻¹ ≤ 1 - ε / 4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith

/-- **Part 2.** The trace distance between the vacuum and the thermal state is at least `ε/4`.
By uniqueness of the characteristic function, `ρ₀ = |0⟩⟨0|` and `ρ₁ = det(1 − R)Γ(R)` with `R = r • 1`; then
`⟨0|ρ₀|0⟩ = 1`, `⟨0|ρ₁|0⟩ = (1 − r)ⁿ`, and the vacuum test gives `½‖ρ₀ − ρ₁‖₁ ≥ 1 − (1 − r)ⁿ ≥ ε/4`. -/
private lemma quantum_part {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (ρ₀ ρ₁ : State (Occupation (Fin n)))
    (h₀ : IsGaussianState ρ₀ 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)))
    (h₁ : IsGaussianState ρ₁ 0
      ((1 / 2 * (1 + ε / n) : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))) :
    ENNReal.ofReal (ε / 4) ≤ traceDist ρ₀.coefficients ρ₁.coefficients := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the vacuum
  obtain ⟨ρv, hv, hvG⟩ := vacuum_isGaussianState n
  have e0 : ρ₀.coefficients = ρv.coefficients :=
    state_ext_characteristic ρ₀ ρv fun ξ => (h₀.2 ξ).trans (hvG.2 ξ).symm
  -- the thermal state
  set x : ℝ := ε / n with hx
  have hx0 : 0 < x := by positivity
  set r : ℝ := x / (2 + x) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]
    linarith
  obtain ⟨ρt, ht, htG⟩ := fugacity_isGaussianState ((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (smul_one_posSemidef r hr0) (one_sub_smul_one_posDef r hr1)
  have hrx : (1 + r) / (1 - r) = 1 + x := by
    rw [hr]
    field_simp
    ring
  rw [thermal_cov r hr1, hrx] at htG
  have e1 : ρ₁.coefficients = ρt.coefficients :=
    state_ext_characteristic ρ₁ ρt fun ξ => (h₁.2 ξ).trans (htG.2 ξ).symm
  -- the two vacuum populations
  have hρ00 : (ρ₀.coefficients 0 0).re = 1 := by
    rw [e0, hv]
    simp
  have hρ11 : (ρ₁.coefficients 0 0).re = (1 - r) ^ n := by
    rw [e1, ht]
    unfold fugacityCoeff
    rw [Matrix.smul_apply, (gammaFock_one_photon _ ⟨0, hn⟩ ⟨0, hn⟩).1, one_sub_smul_one,
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin, smul_eq_mul, mul_one, mul_one,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have key := traceSize_ge_two_diag ρ₀.coefficients ρ₁.coefficients ρ₀.density ρ₁.density
    (0 : Occupation (Fin n))
  rw [hρ00, hρ11] at key
  have hnum := vac_overlap_bound n hn ε hε hε1
  unfold traceDist
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  refine le_trans ?_ key
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-! ### Part 1: classical total variation distance -/

/-- An isotropic centred Gaussian `N(0, v·1)` on `EuclideanSpace ℝ ι` is the image of the product of
one-dimensional Gaussians `N(0, v)` (equality of characteristic functions). -/
private lemma mvg_eq_map_pi {ι : Type} [Fintype ι] [DecidableEq ι] (v : ℝ≥0) :
    multivariateGaussian (0 : EuclideanSpace ℝ ι) ((v : ℝ) • (1 : Matrix ι ι ℝ)) =
      (Measure.pi (fun _ : ι => gaussianReal 0 v)).map (WithLp.toLp 2) := by
  have hS : ((v : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul v.coe_nonneg
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian hS, charFun_pi]
  simp_rw [charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, mul_zero, zero_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Density of `N(0,a)` with respect to `N(0,b)` on the line:
`√(b/a) · exp(−(1/(2a) − 1/(2b)) t²)`. -/
private def gRatio (a b : ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (b / a) * Real.exp (-(1 / (2 * a) - 1 / (2 * b)) * t ^ 2)

private lemma gRatio_nonneg (a b t : ℝ) : 0 ≤ gRatio a b t := by
  unfold gRatio
  positivity

private lemma measurable_gRatio (a b : ℝ) : Measurable (gRatio a b) := by
  unfold gRatio
  fun_prop

/-- Pointwise: (Lebesgue density of `N(0,b)`) × `gRatio a b` = Lebesgue density of `N(0,a)`. -/
private lemma gaussianPDFReal_mul_gRatio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    gaussianPDFReal 0 b.toNNReal t * gRatio a b t = gaussianPDFReal 0 a.toNNReal t := by
  unfold gaussianPDFReal gRatio
  rw [Real.coe_toNNReal a ha.le, Real.coe_toNNReal b hb.le]
  have h1 : (√(2 * Real.pi * b))⁻¹ * √(b / a) = (√(2 * Real.pi * a))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp
  have h2 : Real.exp (-(t - 0) ^ 2 / (2 * b)) * Real.exp (-(1 / (2 * a) - 1 / (2 * b)) * t ^ 2) =
      Real.exp (-(t - 0) ^ 2 / (2 * a)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc (√(2 * Real.pi * b))⁻¹ * Real.exp (-(t - 0) ^ 2 / (2 * b)) *
        (√(b / a) * Real.exp (-(1 / (2 * a) - 1 / (2 * b)) * t ^ 2))
      = ((√(2 * Real.pi * b))⁻¹ * √(b / a)) * (Real.exp (-(t - 0) ^ 2 / (2 * b)) *
          Real.exp (-(1 / (2 * a) - 1 / (2 * b)) * t ^ 2)) := by ring
    _ = _ := by rw [h1, h2]

/-- `N(0,a) = gRatio a b · N(0,b)` on the line. -/
private lemma gaussianReal_withDensity_gRatio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    gaussianReal 0 a.toNNReal =
      (gaussianReal 0 b.toNNReal).withDensity (fun t => ENNReal.ofReal (gRatio a b t)) := by
  have ha' : a.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  have hb' : b.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hb).ne'
  rw [gaussianReal_of_var_ne_zero _ ha', gaussianReal_of_var_ne_zero _ hb',
    ← withDensity_mul _ (measurable_gaussianPDF 0 _) (measurable_gRatio a b).ennreal_ofReal]
  congr 1
  funext t
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_mul_gRatio a b ha hb]

/-- A finite power of a measure with a density has the product density: if `μ = g · ν` on the line then
`μ^{⊗ι} = (∏ᵢ g(yᵢ)) · ν^{⊗ι}` (the two measures agree on measurable boxes, by Fubini for products). -/
private lemma pi_withDensity_ofReal {ι : Type} [Fintype ι] (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (g : ℝ → ℝ) (hg : Measurable g)
    (hg0 : ∀ t, 0 ≤ g t) (hμ : μ = ν.withDensity (fun t => ENNReal.ofReal (g t))) :
    Measure.pi (fun _ : ι => μ) =
      (Measure.pi (fun _ : ι => ν)).withDensity (fun y => ENNReal.ofReal (∏ i, g (y i))) := by
  have hgi : Integrable g ν := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)]
    have h1 : ∫⁻ t, ENNReal.ofReal (g t) ∂ν = μ Set.univ := by
      rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, measure_univ]
    exact ENNReal.one_lt_top
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ y : ι → ℝ, (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, g (y i))) y =
      ENNReal.ofReal (∏ i, (s i).indicator g (y i)) := by
    intro y
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hy i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]
      simp
  simp_rw [hind]
  have hint : ∀ i, Integrable ((s i).indicator g) ν := fun i => hgi.indicator (hs i)
  have hnn : ∀ i t, 0 ≤ (s i).indicator g t := fun i t => Set.indicator_nonneg (fun t _ => hg0 t) _
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
      (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => hnn i (y i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun t => hnn i t)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hμ, withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (ae_of_all _ hg0)]

/-- **Total variation from the χ² divergence.** If `P` has density `g` with respect to `Q` and
`∫ g² dQ ≤ 1 + χ`, then `|P(A) − Q(A)| ≤ √χ / 2` for every measurable set `A`.
With `v = g − 1`: `∫ v dQ = 0`, so `P(A) − Q(A) = ∫_A v = −∫_{Aᶜ} v` and `2|P(A) − Q(A)| ≤ ∫ |v| dQ =: m`;
and `m² ≤ ∫ v² dQ = ∫ g² dQ − 1 ≤ χ` because `0 ≤ ∫ (|v| − m)² dQ = ∫ v² dQ − m²`. -/
private lemma tv_le_of_chisq {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (g : Ω → ℝ) (hg : Measurable g)
    (hg0 : ∀ ω, 0 ≤ g ω) (hPQ : P = Q.withDensity (fun ω => ENNReal.ofReal (g ω)))
    (hg2 : Integrable (fun ω => g ω ^ 2) Q) (χ : ℝ) (hχ : ∫ ω, g ω ^ 2 ∂Q ≤ 1 + χ)
    (A : Set Ω) (hA : MeasurableSet A) :
    |(P A).toReal - (Q A).toReal| ≤ Real.sqrt χ / 2 := by
  have hgi : Integrable g Q := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hg2) hg.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (g ω - 1)]
  have hPA : ∀ B : Set Ω, MeasurableSet B → (P B).toReal = ∫ ω in B, g ω ∂Q := by
    intro B hB
    rw [hPQ, withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (ae_of_all _ hg0),
      ENNReal.toReal_ofReal (integral_nonneg fun ω => hg0 ω)]
  have hQA : ∀ B : Set Ω, (Q B).toReal = ∫ ω in B, (1 : ℝ) ∂Q := by
    intro B
    rw [setIntegral_const]
    simp [Measure.real]
  have hint1 : ∫ ω, g ω ∂Q = 1 := by
    have h := hPA Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ] at h
    simpa using h.symm
  set v : Ω → ℝ := fun ω => g ω - 1 with hv
  have hvi : Integrable v Q := hgi.sub (integrable_const 1)
  have hv0 : ∫ ω, v ω ∂Q = 0 := by
    rw [hv, integral_sub hgi (integrable_const 1), hint1]
    simp
  have hdiff : (P A).toReal - (Q A).toReal = ∫ ω in A, v ω ∂Q := by
    rw [hPA A hA, hQA A, ← integral_sub hgi.integrableOn (integrable_const 1).integrableOn]
  have hcompl : ∫ ω in A, v ω ∂Q + ∫ ω in Aᶜ, v ω ∂Q = 0 := by
    rw [integral_add_compl hA hvi, hv0]
  have habs : Integrable (fun ω => |v ω|) Q := hvi.abs
  set m : ℝ := ∫ ω, |v ω| ∂Q with hm
  have h1 : |∫ ω in A, v ω ∂Q| ≤ ∫ ω in A, |v ω| ∂Q := abs_integral_le_integral_abs
  have h2 : |∫ ω in Aᶜ, v ω ∂Q| ≤ ∫ ω in Aᶜ, |v ω| ∂Q := abs_integral_le_integral_abs
  have h3 : ∫ ω in A, |v ω| ∂Q + ∫ ω in Aᶜ, |v ω| ∂Q = m := integral_add_compl hA habs
  have h4 : 2 * |∫ ω in A, v ω ∂Q| ≤ m := by
    have h5 : ∫ ω in Aᶜ, v ω ∂Q = -∫ ω in A, v ω ∂Q := by linarith
    rw [h5, abs_neg] at h2
    linarith
  have e2 : (fun ω => v ω ^ 2) = fun ω => g ω ^ 2 - 2 * g ω + 1 := by
    funext ω
    simp only [hv]
    ring
  have hv2 : Integrable (fun ω => v ω ^ 2) Q := by
    rw [e2]
    exact (hg2.sub (hgi.const_mul 2)).add (integrable_const 1)
  have hv2int : ∫ ω, v ω ^ 2 ∂Q ≤ χ := by
    have hi1 : Integrable (fun ω => g ω ^ 2 - 2 * g ω) Q := hg2.sub (hgi.const_mul 2)
    have hi2 : Integrable (fun ω => 2 * g ω) Q := hgi.const_mul 2
    rw [e2, integral_add hi1 (integrable_const 1), integral_sub hg2 hi2, integral_const_mul, hint1]
    simp
    linarith
  have hm2 : m ^ 2 ≤ ∫ ω, v ω ^ 2 ∂Q := by
    have hnn : 0 ≤ ∫ ω, (|v ω| - m) ^ 2 ∂Q := integral_nonneg fun ω => sq_nonneg _
    have e : (fun ω => (|v ω| - m) ^ 2) = fun ω => v ω ^ 2 - 2 * m * |v ω| + m ^ 2 := by
      funext ω
      rw [sub_sq, sq_abs]
      ring
    have hi2 : Integrable (fun ω => 2 * m * |v ω|) Q := habs.const_mul _
    have hi1 : Integrable (fun ω => v ω ^ 2 - 2 * m * |v ω|) Q := hv2.sub hi2
    rw [e, integral_add hi1 (integrable_const _), integral_sub hv2 hi2, integral_const_mul] at hnn
    simp at hnn
    nlinarith
  have hmle : m ≤ Real.sqrt χ := Real.le_sqrt_of_sq_le (hm2.trans hv2int)
  rw [hdiff]
  linarith

/-- A uniform bound on `|μ(A) − ν(A)|` bounds the supremum `tvDist μ ν`. -/
private lemma tvDist_le_of_forall {X : Type} [MeasurableSpace X] (μ ν : Measure X) (c : ℝ)
    (h : ∀ A, MeasurableSet A → |(μ A).toReal - (ν A).toReal| ≤ c) : tvDist μ ν ≤ c := by
  unfold tvDist
  refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  exact h A hA

/-- The square of the density of `N(0,a)` relative to `N(0,b)` is a multiple of the density of
`N(0,c)` relative to `N(0,b)`, where `1/c = 2/a − 1/b`. -/
private lemma gRatio_sq (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hc' : 1 / c = 2 / a - 1 / b) (t : ℝ) :
    gRatio a b t ^ 2 = (b / a * Real.sqrt (c / b)) * gRatio c b t := by
  unfold gRatio
  have h1 : Real.sqrt (c / b) * Real.sqrt (b / c) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h : c / b * (b / c) = 1 := by field_simp
    rw [h, Real.sqrt_one]
  have h2 : Real.exp (-(1 / (2 * a) - 1 / (2 * b)) * t ^ 2) ^ 2 =
      Real.exp (-(1 / (2 * c) - 1 / (2 * b)) * t ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have h : 1 / (2 * c) = 1 / a - 1 / (2 * b) := by
      have h' : 1 / (2 * c) = (1 / c) / 2 := by ring
      rw [h', hc']
      ring
    rw [h]
    push_cast
    ring
  rw [mul_pow, Real.sq_sqrt (by positivity), h2]
  calc b / a * Real.exp (-(1 / (2 * c) - 1 / (2 * b)) * t ^ 2)
      = b / a * (Real.sqrt (c / b) * Real.sqrt (b / c)) *
          Real.exp (-(1 / (2 * c) - 1 / (2 * b)) * t ^ 2) := by rw [h1, mul_one]
    _ = _ := by ring

/-- Total variation between two isotropic product Gaussians via the χ² divergence. With `G = ∏ᵢ gRatio a b (yᵢ)`
the density of `N(0,a)^{⊗ι}` relative to `N(0,b)^{⊗ι}`, `G² = K^{|ι|} · H` where `H` is the density of
`N(0,c)^{⊗ι}` relative to `N(0,b)^{⊗ι}` and `K = (b/a)√(c/b)`; as `∫ H dN(0,b)^{⊗ι} = 1`,
`∫ G² dN(0,b)^{⊗ι} = K^{|ι|}`. -/
private lemma classical_core {ι : Type} [Fintype ι] (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hc' : 1 / c = 2 / a - 1 / b) (χ : ℝ)
    (hχ : (b / a * Real.sqrt (c / b)) ^ Fintype.card ι ≤ 1 + χ) (B : Set (ι → ℝ))
    (hB : MeasurableSet B) :
    |((Measure.pi (fun _ : ι => gaussianReal 0 a.toNNReal)) B).toReal -
        ((Measure.pi (fun _ : ι => gaussianReal 0 b.toNNReal)) B).toReal| ≤ Real.sqrt χ / 2 := by
  set K : ℝ := b / a * Real.sqrt (c / b) with hK
  have hG := pi_withDensity_ofReal (ι := ι) (gaussianReal 0 b.toNNReal) (gaussianReal 0 a.toNNReal)
    (gRatio a b) (measurable_gRatio a b) (gRatio_nonneg a b)
    (gaussianReal_withDensity_gRatio a b ha hb)
  have hH := pi_withDensity_ofReal (ι := ι) (gaussianReal 0 b.toNNReal) (gaussianReal 0 c.toNNReal)
    (gRatio c b) (measurable_gRatio c b) (gRatio_nonneg c b)
    (gaussianReal_withDensity_gRatio c b hc hb)
  have hm : ∀ a' : ℝ, Measurable (fun y : ι → ℝ => ∏ i, gRatio a' b (y i)) := fun a' =>
    Finset.measurable_prod _ fun i _ => (measurable_gRatio a' b).comp (measurable_pi_apply i)
  have hnn : ∀ (a' : ℝ) (y : ι → ℝ), 0 ≤ ∏ i, gRatio a' b (y i) := fun a' y =>
    Finset.prod_nonneg fun i _ => gRatio_nonneg _ _ _
  have hHl : ∫⁻ y, ENNReal.ofReal (∏ i, gRatio c b (y i))
      ∂(Measure.pi (fun _ : ι => gaussianReal 0 b.toNNReal)) = 1 := by
    have h := congrArg (fun μ : Measure (ι → ℝ) => μ Set.univ) hH
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hHi : Integrable (fun y : ι → ℝ => ∏ i, gRatio c b (y i))
      (Measure.pi (fun _ : ι => gaussianReal 0 b.toNNReal)) := by
    refine ⟨(hm c).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hnn c)), hHl]
    exact ENNReal.one_lt_top
  have hH1 : ∫ y, ∏ i, gRatio c b (y i)
      ∂(Measure.pi (fun _ : ι => gaussianReal 0 b.toNNReal)) = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ (hnn c))
    rw [hHl] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (integral_nonneg (hnn c)), ENNReal.toReal_one] at h'
  have hsq : (fun y : ι → ℝ => (∏ i, gRatio a b (y i)) ^ 2) =
      fun y => K ^ Fintype.card ι * ∏ i, gRatio c b (y i) := by
    funext y
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => gRatio_sq a b c ha hb hc hc' (y i),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hi2 : Integrable (fun y : ι → ℝ => (∏ i, gRatio a b (y i)) ^ 2)
      (Measure.pi (fun _ : ι => gaussianReal 0 b.toNNReal)) := by
    rw [hsq]
    exact hHi.const_mul _
  have hint2 : ∫ y : ι → ℝ, (∏ i, gRatio a b (y i)) ^ 2
      ∂(Measure.pi (fun _ : ι => gaussianReal 0 b.toNNReal)) ≤ 1 + χ := by
    rw [hsq, integral_const_mul, hH1, mul_one]
    exact hχ
  exact tv_le_of_chisq (Measure.pi (fun _ : ι => gaussianReal 0 a.toNNReal))
    (Measure.pi (fun _ : ι => gaussianReal 0 b.toNNReal)) (fun y => ∏ i, gRatio a b (y i))
    (hm a) (hnn a) hG hi2 χ hint2 B hB

/-- `((1+x)²/(1+2x))ⁿ ≤ (1 + x²)ⁿ ≤ exp(n x²) = exp(ε²/n) ≤ 1 + 2ε²/n ≤ 1 + 4ε²/n` for `x = ε/n`, using
`eˢ ≤ 1 + s + s²` on `[0, 1]`. -/
private lemma chisq_bound (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ((1 + ε / n) ^ 2 / (1 + 2 * (ε / n))) ^ n ≤ 1 + 4 * ε ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x := ε / n with hx
  have hx0 : 0 < x := by positivity
  have h1 : (1 + x) ^ 2 / (1 + 2 * x) ≤ 1 + x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hx0 3]
  have h2 : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
  have h3 : ((1 + x) ^ 2 / (1 + 2 * x)) ^ n ≤ Real.exp (x ^ 2) ^ n :=
    pow_le_pow_left₀ (by positivity) (h1.trans h2) n
  rw [← Real.exp_nat_mul] at h3
  set s : ℝ := n * x ^ 2 with hs
  have hs_eq : s = ε ^ 2 / n := by
    rw [hs, hx]
    field_simp
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs_eq, div_le_one hn']
    nlinarith
  have h4 := Real.abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_nonneg hs0]; exact hs1)
  have h5 : Real.exp s ≤ 1 + s + s ^ 2 := by
    have h := (abs_le.mp h4).2
    linarith
  have h6 : s ^ 2 ≤ s := by nlinarith
  have h7 : 4 * ε ^ 2 / n = 4 * s := by
    rw [hs_eq]
    ring
  rw [h7]
  linarith

/-- **Part 1.** `TV(N(0, ½·1), N(0, ½(1 + ε/n)·1)) ≤ ε/√n` on `ℝ^{2n}`: with `a = ½`, `b = ½(1 + x)`,
`c = (1+x)/(2(1+2x))`, `x = ε/n`, one has `K² = (1+x)²/(1+2x)`, hence `χ² + 1 = (K²)ⁿ ≤ 1 + 4ε²/n` and
`TV ≤ ½ √(4ε²/n) = ε/√n`. -/
private lemma classical_part {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    tvDist (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
          ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
          ((1 / 2 * (1 + ε / n) : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))) ≤
      ε / Real.sqrt n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 < ε / n := by positivity
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hb0 : (0 : ℝ) < 1 / 2 * (1 + ε / n) := by positivity
  have hc0 : (0 : ℝ) < (1 + ε / n) / (2 * (1 + 2 * (ε / n))) := by positivity
  have hc' : 1 / ((1 + ε / n) / (2 * (1 + 2 * (ε / n)))) = 2 / (1 / 2) - 1 / (1 / 2 * (1 + ε / n)) := by
    field_simp
    ring
  have key0 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
      ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) =
      (Measure.pi (fun _ : Fin n ⊕ Fin n => gaussianReal 0 (1 / 2 : ℝ).toNNReal)).map
        (WithLp.toLp 2) := by
    have h := mvg_eq_map_pi (ι := Fin n ⊕ Fin n) (1 / 2 : ℝ).toNNReal
    rwa [Real.coe_toNNReal _ ha0.le] at h
  have key1 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
      ((1 / 2 * (1 + ε / n) : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) =
      (Measure.pi (fun _ : Fin n ⊕ Fin n => gaussianReal 0 (1 / 2 * (1 + ε / n) : ℝ).toNNReal)).map
        (WithLp.toLp 2) := by
    have h := mvg_eq_map_pi (ι := Fin n ⊕ Fin n) (1 / 2 * (1 + ε / n) : ℝ).toNNReal
    rwa [Real.coe_toNNReal _ hb0.le] at h
  rw [key0, key1]
  apply tvDist_le_of_forall
  intro A hA
  have hmeas : Measurable (WithLp.toLp 2 : (Fin n ⊕ Fin n → ℝ) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    WithLp.measurable_toLp 2 _
  rw [Measure.map_apply hmeas hA, Measure.map_apply hmeas hA]
  have hχ : ((1 / 2 * (1 + ε / n)) / (1 / 2) *
      Real.sqrt ((1 + ε / n) / (2 * (1 + 2 * (ε / n))) / (1 / 2 * (1 + ε / n)))) ^
        Fintype.card (Fin n ⊕ Fin n) ≤ 1 + 4 * ε ^ 2 / n := by
    rw [Fintype.card_sum, Fintype.card_fin, pow_add, ← mul_pow]
    refine le_trans (le_of_eq ?_) (chisq_bound n hn ε hε hε1)
    congr 1
    have h1 : (1 + ε / n) / (2 * (1 + 2 * (ε / n))) / (1 / 2 * (1 + ε / n)) =
        1 / (1 + 2 * (ε / n)) := by
      field_simp
    rw [h1, mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
    field_simp
  have hcore := classical_core (ι := Fin n ⊕ Fin n) (1 / 2) (1 / 2 * (1 + ε / n))
    ((1 + ε / n) / (2 * (1 + 2 * (ε / n)))) ha0 hb0 hc0 hc' (4 * ε ^ 2 / n) hχ _ (hmeas hA)
  refine hcore.trans (le_of_eq ?_)
  have h2 : 4 * ε ^ 2 / n = (2 * ε / Real.sqrt n) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn'.le]
    ring
  rw [h2, Real.sqrt_sq (by positivity)]
  ring

/-! ### The statement -/

theorem solution {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (ρ₀ ρ₁ : State (Occupation (Fin n)))
    (h₀ : IsGaussianState ρ₀ 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)))
    (h₁ : IsGaussianState ρ₁ 0
      ((1 / 2 * (1 + ε / n) : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))) :
    tvDist (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
          ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
          ((1 / 2 * (1 + ε / n) : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))) ≤ ε / Real.sqrt n ∧
      ENNReal.ofReal (ε / 4) ≤ traceDist ρ₀.coefficients ρ₁.coefficients ∧
      ENNReal.ofReal (1 / 4 * Real.sqrt n *
          tvDist (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
              ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)))
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
              ((1 / 2 * (1 + ε / n) : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)))) ≤
        traceDist ρ₀.coefficients ρ₁.coefficients := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have h1 := classical_part hn ε hε hε1
  have h2 := quantum_part hn ε hε hε1 ρ₀ ρ₁ h₀ h₁
  refine ⟨h1, h2, le_trans (ENNReal.ofReal_le_ofReal ?_) h2⟩
  calc 1 / 4 * Real.sqrt n *
        tvDist (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
            ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
            ((1 / 2 * (1 + ε / n) : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)))
      ≤ 1 / 4 * Real.sqrt n * (ε / Real.sqrt n) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε / 4 := by
        field_simp

end
