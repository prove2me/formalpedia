-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvJumpKernelIntegrability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:12:07.927768+00:00
-- url     : https://prove2.me/submissions/92712dc6-18d1-4abb-98b6-fd3344d3f224

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_d9.hex_f9.Thm_RefractedLevy2010_Bridges_bvNegativeTailLocal

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (m : ℝ) (hm : 0 ≤ m) :
    let J (s : ℝ) := ∫ y in Iio (-s), W (s+y+m) ∂X.ν
    Measurable J ∧ (∀ s, 0 ≤ J s) ∧
      (∀ R : ℝ, 0 ≤ R → IntegrableOn J (Ioc 0 R)) ∧
      ∀ θ : ℝ, 0 < θ → IntegrableOn (fun s => Real.exp (-(θ*s))*J s) (Ioi 0) := by
  let J (s : ℝ) := ∫ y in Iio (-s), W (s+y+m) ∂X.ν
  let N (s : ℝ) := (X.ν (Iio (-s))).toReal
  have hν : IsLevyMeasure X.ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)) X.ν_Ici,
      X.ν_integrable⟩
  letI : SigmaFinite X.ν := hν.sigmaFinite
  obtain ⟨hfin,hN⟩ := RefractedLevy2010.Bridges.bvNegativeTailLocal X hBV
  have hpos (s : ℝ) : 0 ≤ W s := by
    by_cases hh : 0 ≤ s
    · exact hW.2.1 s hh
    · rw [hW.1 s (lt_of_not_ge hh)]
  have hWm : Measurable W := by
    have hM := hW.2.2.1.measurable_piecewise continuousOn_const measurableSet_Ici
      (f := W) (g := fun _ : ℝ => (0 : ℝ))
    have hEq : (Ici (0 : ℝ)).piecewise W (fun _ => 0) = W := by
      funext x
      by_cases hx : 0 ≤ x
      · simp [hx]
      · simp [hx,hW.1 x (lt_of_not_ge hx)]
    rwa [hEq] at hM
  have hJm : Measurable J := by
    let k : ℝ × ℝ → ℝ := {v : ℝ × ℝ | v.2 < -v.1}.indicator
      (fun v => W (v.1+v.2+m))
    have hk : Measurable k := (hWm.comp ((measurable_fst.add measurable_snd).add_const m)).indicator
      (measurableSet_lt measurable_snd measurable_fst.neg)
    have hkI : Measurable (fun s : ℝ => ∫ y, k (s,y) ∂X.ν) :=
      hk.stronglyMeasurable.integral_prod_right'.measurable
    have hE : (fun s : ℝ => ∫ y, k (s,y) ∂X.ν) = J := by
      funext s
      change (∫ y, (Iio (-s)).indicator (fun y => W (s+y+m)) y ∂X.ν) = _
      rw [integral_indicator measurableSet_Iio]
    rwa [hE] at hkI
  have hnJ (s : ℝ) : 0 ≤ J s := integral_nonneg fun y => hpos _
  have hB (s : ℝ) (hs : 0 < s) : J s ≤ W m * N s := by
    let μ := X.ν.restrict (Iio (-s))
    letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hfin s hs).ne
    have hA (y : ℝ) (hy : y ∈ Iio (-s)) : W (s+y+m) ≤ W m := by
      have hh : s+y+m ≤ m := by linarith [mem_Iio.mp hy]
      by_cases hz : 0 ≤ s+y+m
      · exact hW.2.2.2.1 (mem_Ici.mpr hz) (mem_Ici.mpr hm) hh
      · rw [hW.1 _ (lt_of_not_ge hz)]
        exact hpos m
    have hae : ∀ᵐ y ∂μ, W (s+y+m) ≤ W m :=
      (ae_restrict_iff' measurableSet_Iio).2 (Eventually.of_forall hA)
    have hwi : Integrable (fun y => W (s+y+m)) μ := (integrable_const (W m)).mono'
      (hWm.comp ((measurable_const.add measurable_id).add_const m)).aestronglyMeasurable
      (hae.mono fun y hy => by simpa [Real.norm_eq_abs,abs_of_nonneg (hpos _)] using hy)
    calc
      J s ≤ ∫ _ : ℝ, W m ∂μ := integral_mono_ae hwi (integrable_const _) hae
      _ = W m * N s := by
        simp [μ,N,integral_const,Measure.restrict_apply,measureReal_def,mul_comm]
  have hLoc (R : ℝ) (hR : 0 ≤ R) : IntegrableOn J (Ioc 0 R) :=
    ((hN R hR).const_mul (W m)).mono' hJm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => by
        simpa [Real.norm_eq_abs,abs_of_nonneg (hnJ s)] using hB s hs.1))
  refine ⟨hJm,hnJ,hLoc,?_⟩
  intro θ hθ
  let e (s : ℝ) := Real.exp (-(θ*s))
  have hem : Measurable e := by fun_prop
  have hA : IntegrableOn (fun s => e s*J s) (Ioc 0 1) :=
    (hLoc 1 zero_le_one).mono' (hem.mul hJm).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnJ _))]
        exact mul_le_of_le_one_left (hnJ _) (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hθ.le hs.1.le)))))
  have hef : IntegrableOn e (Ioi 1) := by
    simpa only [e,neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 1
  have hB' : IntegrableOn (fun s => e s*J s) (Ioi 1) :=
    (hef.mul_const (W m * N 1)).mono' (hem.mul hJm).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnJ _))]
        apply mul_le_mul_of_nonneg_left ((hB s ((zero_lt_one : (0 : ℝ) < 1).trans hs)).trans ?_)
          (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ (hpos m)
        exact ENNReal.toReal_mono (hfin 1 zero_lt_one).ne
          (measure_mono (Iio_subset_Iio (neg_le_neg hs.le)))))
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one)]
  exact hA.union hB'
