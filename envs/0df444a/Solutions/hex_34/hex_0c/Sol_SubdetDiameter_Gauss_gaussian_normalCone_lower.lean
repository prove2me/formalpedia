-- Prove2me | solution 1 for SubdetDiameter.Gauss.gaussian_normalCone_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:15.664653+00:00
-- url     : https://prove2.me/submissions/08f1215f-49e2-4901-b709-6cbba83390c6

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_fe.hex_43.Thm_SubdetDiameter_Gauss_tight_basis
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_gaussian_normalCone_lower
lemma rowVec_norm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ)
    (hΔ : SubdetDiameter.Polytope.SubdetBound A Δ) (i : Fin m) :
    ‖SubdetDiameter.Polytope.rowVec A i‖ ≤ Real.sqrt n * Δ := by
  have hent : ∀ j, |(A i j : ℝ)| ≤ Δ := by
    intro j
    have h := hΔ 1 le_rfl (fun _ => i) (fun _ => j)
    rw [Matrix.det_unique] at h
    simp only [Matrix.submatrix_apply] at h
    exact_mod_cast h
  rw [EuclideanSpace.norm_eq]
  have : ∑ j, ‖(SubdetDiameter.Polytope.rowVec A i) j‖ ^ 2 ≤ ∑ _j : Fin n, (Δ : ℝ) ^ 2 := by
    apply Finset.sum_le_sum
    intro j _
    simp only [SubdetDiameter.Polytope.rowVec, PiLp.toLp_apply, Real.norm_eq_abs]
    have := hent j
    have h0 : 0 ≤ |(A i j : ℝ)| := abs_nonneg _
    nlinarith
  calc Real.sqrt (∑ j, ‖(SubdetDiameter.Polytope.rowVec A i) j‖ ^ 2)
      ≤ Real.sqrt (∑ _j : Fin n, (Δ : ℝ) ^ 2) := Real.sqrt_le_sqrt this
    _ = Real.sqrt n * Δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
end SubdetDiameter.Gauss.Aux_gaussian_normalCone_lower
open SubdetDiameter.Gauss.Aux_gaussian_normalCone_lower in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (Δ : ℕ) (hΔ : SubdetDiameter.Polytope.SubdetBound A Δ) (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b)) :
    ENNReal.ofReal (1 / (Real.sqrt (2 * Real.pi * Real.exp 1) ^ n * ((n : ℝ) * Δ) ^ n)) ≤
      stdGaussian (EuclideanSpace ℝ (Fin n))
        (FirstOrderOpt.ConvexTheory.normalCone
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v) := by
  set P := Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b
  rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔpos
  · subst hΔ0
    have : ((n : ℝ) * ((0 : ℕ) : ℝ)) ^ n = 0 := by
      simp; omega
    rw [this, mul_zero, div_zero, ENNReal.ofReal_zero]
    exact bot_le
  obtain ⟨r, htight, hdet⟩ := SubdetDiameter.Gauss.tight_basis A b v hv
  set Mt : Matrix (Fin n) (Fin n) ℝ := fun i j => (A (r j) i : ℝ) with hMt
  set s : ℝ := 1 / ((n : ℝ) * Δ) with hs
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔpos
  have hspos : 0 < s := by positivity
  set box : Set (Fin n → ℝ) := Set.Icc 0 (fun _ => s) with hbox
  set T : Set (Fin n → ℝ) := (Matrix.toLin' Mt) '' box with hT
  set S : Set (EuclideanSpace ℝ (Fin n)) := (WithLp.toLp 2) '' T with hS
  have hform : ∀ l : Fin n → ℝ, (WithLp.toLp 2 (Matrix.toLin' Mt l) : EuclideanSpace ℝ (Fin n)) =
      ∑ k, l k • SubdetDiameter.Polytope.rowVec A (r k) := by
    intro l
    ext i
    rw [Matrix.toLin'_apply]
    simp [Matrix.mulVec, dotProduct, hMt, SubdetDiameter.Polytope.rowVec, mul_comm]
  have hSN : S ⊆ FirstOrderOpt.ConvexTheory.normalCone P v := by
    rintro x ⟨t, ⟨l, hl, rfl⟩, rfl⟩
    intro y hy
    rw [hform, sum_inner]
    apply Finset.sum_nonpos
    intro k _
    rw [inner_smul_left, inner_sub_right, htight k]
    have hyk : ⟪SubdetDiameter.Polytope.rowVec A (r k), y⟫ ≤ b (r k) := hy (r k)
    have hlk : 0 ≤ l k := hl.1 k
    simp only [conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hlk (by linarith)
  have hSB : ∀ x ∈ S, ‖x‖ ^ 2 ≤ n := by
    rintro x ⟨t, ⟨l, hl, rfl⟩, rfl⟩
    rw [hform]
    have h1 : ‖∑ k, l k • SubdetDiameter.Polytope.rowVec A (r k)‖ ≤ Real.sqrt n := by
      calc ‖∑ k, l k • SubdetDiameter.Polytope.rowVec A (r k)‖
          ≤ ∑ k, ‖l k • SubdetDiameter.Polytope.rowVec A (r k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin n, s * (Real.sqrt n * Δ) := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hl.1 k)]
          exact mul_le_mul (hl.2 k) (rowVec_norm_le A Δ hΔ (r k)) (norm_nonneg _) hspos.le
        _ = Real.sqrt n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
          field_simp
    have h0 := norm_nonneg (∑ k, l k • SubdetDiameter.Polytope.rowVec A (r k))
    calc _ ≤ Real.sqrt n ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hTc : IsCompact T := isCompact_Icc.image (Matrix.toLin' Mt).continuous_of_finiteDimensional
  have hSc : IsCompact S := hTc.image (PiLp.continuous_toLp 2 _)
  have hTm : MeasurableSet T := hTc.measurableSet
  have hSm : MeasurableSet S := hSc.measurableSet
  have hvolS : volume S = volume T := by
    rw [← (PiLp.volume_preserving_toLp (Fin n)).map_eq, Measure.map_apply (by fun_prop) hSm]
    congr 1
    ext t
    simp [hS]
  have hdetM : (1 : ℝ) ≤ |Mt.det| := by
    have : Mt = ((A.submatrix r id).map (Int.cast : ℤ → ℝ)).transpose := by
      ext i j; simp [hMt]
    rw [this, Matrix.det_transpose, show ((A.submatrix r id).map (Int.cast : ℤ → ℝ)) =
      (Int.castRingHom ℝ).mapMatrix (A.submatrix r id) from rfl, ← RingHom.map_det]
    simp only [eq_intCast]
    have : (1 : ℤ) ≤ |(A.submatrix r id).det| := Int.one_le_abs hdet
    exact_mod_cast this
  have hvolT : ENNReal.ofReal (s ^ n) ≤ volume T := by
    rw [hT, MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin', hbox, Real.volume_Icc_pi]
    simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hspos.le]
    calc ENNReal.ofReal (s ^ n) = 1 * ENNReal.ofReal (s ^ n) := (one_mul _).symm
      _ ≤ ENNReal.ofReal |Mt.det| * ENNReal.ofReal (s ^ n) := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hdetM
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(n : ℝ) / 2) with hc
  have hdens : ∀ x ∈ S, ENNReal.ofReal c ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖x‖ ^ 2 / 2)) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have := hSB x hx
    linarith
  have hγS : ENNReal.ofReal c * volume S ≤ stdGaussian (EuclideanSpace ℝ (Fin n)) S := by
    rw [SubdetDiameter.Gauss.stdGaussian_density, withDensity_apply _ hSm, ← setLIntegral_const]
    exact setLIntegral_mono' hSm hdens
  have hfinal : 1 / (Real.sqrt (2 * Real.pi * Real.exp 1) ^ n * ((n : ℝ) * Δ) ^ n) =
      c * s ^ n := by
    rw [hc, hs]
    have h2 : Real.sqrt (2 * Real.pi * Real.exp 1) = Real.sqrt (2 * Real.pi) * Real.exp (1/2) := by
      rw [Real.sqrt_mul (by positivity)]
      congr 1
      rw [show Real.exp 1 = Real.exp (1/2) ^ 2 by rw [← Real.exp_nat_mul]; norm_num,
        Real.sqrt_sq (Real.exp_pos _).le]
    have h3 : Real.exp (-(n : ℝ) / 2) = (Real.exp (1/2))⁻¹ ^ n := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
    rw [h2, h3, mul_pow, div_pow, one_pow, inv_pow, inv_pow]
    have : 0 < Real.sqrt (2 * Real.pi) := by positivity
    field_simp
  calc ENNReal.ofReal (1 / (Real.sqrt (2 * Real.pi * Real.exp 1) ^ n * ((n : ℝ) * Δ) ^ n))
      = ENNReal.ofReal c * ENNReal.ofReal (s ^ n) := by
        rw [hfinal, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal c * volume S := by rw [hvolS]; gcongr
    _ ≤ stdGaussian (EuclideanSpace ℝ (Fin n)) S := hγS
    _ ≤ _ := measure_mono hSN
