-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_affine_exterior_generator_integrable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:10:58.933095+00:00
-- url     : https://prove2.me/submissions/6df24c21-3e10-4ec2-b12f-8facadb54d2b

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (v : ℝ → ℝ)
    (S K : ℝ) (hN : ∀ t < 0, v t=S+K*t)
    (hC : ContinuousOn v (Ici 0)) (hC1 : ContDiffOn ℝ 1 v (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative v) : ∀ x > 0, X.GeneratorIntegrable v x := by
  intro x hx
  -- measurability of v
  have hvm : Measurable v := by
    classical
    have : v = (Ici (0:ℝ)).piecewise v (fun t => S + K*t) := by
      ext t; by_cases ht : (0:ℝ) ≤ t
      · simp [Set.piecewise, ht]
      · simp [Set.piecewise, ht, hN t (not_le.1 ht)]
    rw [this]
    exact hC.measurable_piecewise (by fun_prop) measurableSet_Ici
  have hdiff : DifferentiableOn ℝ v (Ioi 0) := hC1.differentiableOn (by norm_num)
  -- constants
  set δ : ℝ := min (x/2) 1 with hδ
  have hδpos : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδx : δ ≤ x/2 := min_le_left _ _
  obtain ⟨C, hC0, hCL⟩ := hLip (x/2) x (by linarith) (by linarith)
  obtain ⟨Mv, hMv⟩ := (isCompact_Icc (a := (0:ℝ)) (b := x)).exists_bound_of_continuousOn
    (hC.mono Icc_subset_Ici_self)
  set A : ℝ := |Mv| + |S| + |K| *x + |v x| with hA
  set B : ℝ := |K| + |deriv v x| with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set M : ℝ := C + (A+B)/δ^2 with hM
  have hδ2 : 0 < δ^2 := by positivity
  have hAB : (A+B)/δ^2 * δ^2 = A + B := by field_simp
  have hABd : 0 ≤ (A+B)/δ^2 := by positivity
  -- pointwise bound
  set h := SpectrallyNegativeLevy.generatorIntegrand v x with hh
  have hfar : ∀ y < 0, y ≤ -δ → |h y| ≤ A + B*|y| := by
    intro y hy0 hyd
    have hv1 : |v (x+y)| ≤ |Mv| + |S| + |K| *x + |K| *|y| := by
      by_cases hxy : 0 ≤ x + y
      · have := hMv (x+y) ⟨hxy, by linarith⟩
        rw [Real.norm_eq_abs] at this
        have := le_abs_self Mv
        nlinarith [abs_nonneg S, abs_nonneg K, abs_nonneg y]
      · rw [hN _ (not_le.1 hxy)]
        calc |S + K*(x+y)| ≤ |S| + |K*(x+y)| := abs_add_le _ _
          _ = |S| + |K| *|x+y| := by rw [abs_mul]
          _ ≤ |S| + |K| *(x + |y|) := by
              gcongr
              exact (abs_add_le x y).trans (by rw [abs_of_pos hx])
          _ ≤ _ := by nlinarith [abs_nonneg Mv, abs_nonneg K, abs_nonneg y]
    have hind : |deriv v x * y * (Ioo (-1:ℝ) 1).indicator 1 y| ≤ |deriv v x| * |y| := by
      rw [abs_mul, abs_mul]
      have : |(Ioo (-1:ℝ) 1).indicator (1 : ℝ → ℝ) y| ≤ 1 := by
        by_cases hi : y ∈ Ioo (-1:ℝ) 1 <;> simp [hi]
      exact mul_le_of_le_one_right (by positivity) this
    simp only [hh, SpectrallyNegativeLevy.generatorIntegrand]
    calc |v (x+y) - v x - deriv v x * y * (Ioo (-1:ℝ) 1).indicator 1 y|
        ≤ |v (x+y)| + |v x| + |deriv v x * y * (Ioo (-1:ℝ) 1).indicator 1 y| := by
          have h1 := abs_sub (v (x+y) - v x) (deriv v x * y * (Ioo (-1:ℝ) 1).indicator 1 y)
          have h2 := abs_sub (v (x+y)) (v x)
          linarith
      _ ≤ A + B*|y| := by rw [hA, hB]; nlinarith
  have hnear : ∀ y < 0, -δ < y → |h y| ≤ C * y^2 := by
    intro y hy0 hyd
    have hy1 : y ∈ Ioo (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hab : x + y < x := by linarith
    have hsub : Icc (x+y) x ⊆ Ioi 0 := fun t ht => by simp only [mem_Ioi]; linarith [ht.1]
    obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope v hab
      ((hdiff.mono hsub).continuousOn) (hdiff.mono (Ioo_subset_Icc_self.trans hsub))
    have hξ' : ξ ∈ Icc (x/2) x := ⟨by linarith [hξ.1], hξ.2.le⟩
    have hL := hCL ξ hξ' x ⟨by linarith, le_rfl⟩
    have hslope : v (x+y) - v x = deriv v ξ * y := by
      rw [hξeq, show x - (x+y) = -y by ring, div_neg, neg_mul, div_mul_cancel₀ _ hy0.ne]; ring
    simp only [hh, SpectrallyNegativeLevy.generatorIntegrand, indicator_of_mem hy1, Pi.one_apply,
      mul_one]
    rw [hslope, show deriv v ξ * y - deriv v x * y = (deriv v ξ - deriv v x) * y by ring, abs_mul]
    have : |ξ - x| ≤ |y| := by
      rw [abs_of_nonpos (by linarith [hξ.2]), abs_of_neg hy0]; linarith [hξ.1]
    calc |deriv v ξ - deriv v x| * |y| ≤ C * |ξ - x| * |y| := by gcongr
      _ ≤ C * |y| * |y| := by gcongr
      _ = C * y^2 := by rw [mul_assoc, ← sq, sq_abs]
  have hG : ∀ y < 0, |h y| ≤ M * min 1 (y^2) + B * (Iic (-1:ℝ)).indicator (fun y => |y|) y := by
    intro y hy0
    by_cases hyd : -δ < y
    · have hy2 : y^2 ≤ 1 := by nlinarith
      rw [min_eq_right hy2]
      have := hnear y hy0 hyd
      have : 0 ≤ B * (Iic (-1:ℝ)).indicator (fun y => |y|) y := by
        apply mul_nonneg hB0; apply indicator_nonneg; intro _ _; exact abs_nonneg _
      nlinarith [sq_nonneg y]
    · push_neg at hyd
      have hf := hfar y hy0 hyd
      by_cases hy1 : y ≤ -1
      · have hy2 : 1 ≤ y^2 := by nlinarith
        rw [min_eq_left hy2, indicator_of_mem (show y ∈ Iic (-1:ℝ) from hy1)]
        have : A ≤ (A+B)/δ^2 := by
          rw [le_div_iff₀ hδ2]
          have hδsq : δ^2 ≤ 1 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hδsq hA0]
        nlinarith
      · push_neg at hy1
        rw [indicator_of_notMem (show y ∉ Iic (-1:ℝ) from fun h => by simp at h; linarith)]
        have hyy : δ^2 ≤ min 1 (y^2) := le_min (by nlinarith) (by nlinarith)
        have hya : |y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have : A + B * |y| ≤ (A+B)/δ^2 * min 1 (y^2) := by
          calc A + B*|y| ≤ A + B := by nlinarith
            _ = (A+B)/δ^2 * δ^2 := hAB.symm
            _ ≤ _ := by gcongr
        have : 0 ≤ C * min 1 (y^2) := mul_nonneg hC0 (le_min zero_le_one (sq_nonneg _))
        simp only [mul_zero, add_zero]
        nlinarith
  -- integrability of the dominating function
  have hmin : Integrable (fun y : ℝ => min 1 (y^2)) X.ν := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y =>
      le_min zero_le_one (sq_nonneg y))]
    exact X.ν_integrable
  have htail : IntegrableOn (fun y : ℝ => |y|) (Iic (-1)) X.ν := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => abs_nonneg y)]
    have : ∫⁻ y in Iic (-1:ℝ), ENNReal.ofReal |y| ∂X.ν =
        ∫⁻ y in Iic (-1:ℝ), ENNReal.ofReal (-y) ∂X.ν := by
      apply setLIntegral_congr_fun measurableSet_Iic
      intro y hy
      have hy' : y ≤ -1 := hy
      show ENNReal.ofReal |y| = ENNReal.ofReal (-y)
      rw [abs_of_neg (by linarith)]
    rw [this]; exact hm
  have hGi : IntegrableOn (fun y => M * min 1 (y^2) + B * (Iic (-1:ℝ)).indicator (fun y => |y|) y)
      (Iio 0) X.ν :=
    ((hmin.const_mul M).add ((htail.integrable_indicator measurableSet_Iic).const_mul B)).integrableOn
  unfold SpectrallyNegativeLevy.GeneratorIntegrable
  refine Integrable.mono' hGi ?_ ?_
  · have hmeas : Measurable (SpectrallyNegativeLevy.generatorIntegrand v x) :=
      ((hvm.comp (measurable_const.add measurable_id)).sub measurable_const).sub
        ((measurable_const.mul measurable_id).mul
          (measurable_const.indicator measurableSet_Ioo))
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    rw [Real.norm_eq_abs]
    exact hG y hy
