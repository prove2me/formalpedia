-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeDiffusionAtomTriplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:04.244067+00:00
-- url     : https://prove2.me/submissions/eee1e03e-2047-4ee3-ad64-9242ad12d7b6

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ρ (Ici 0)=0)
    (c σ v : ℝ) (hσ : 0≤σ) (hv : 0<v) (hlarge : σ<v) :
    let η := ρ + if σ=0 then 0 else ENNReal.ofReal (v^2) • Measure.dirac (-(σ/v))
    IsFiniteMeasure η ∧ η (Ici 0)=0 ∧
    (∫⁻ z,ENNReal.ofReal (min 1 (z^2)) ∂η)<⊤ ∧
    (∫⁻ z in Ioo (-1:ℝ) 0,ENNReal.ofReal |z| ∂η)<⊤ ∧
    ((c - ∫ z in Ioo (-1:ℝ) 0,z ∂η)=(c - ∫ z in Ioo (-1:ℝ) 0,z ∂ρ)+σ*v) ∧
    ∀ θ,0≤θ →
      laplaceExponent c 0 η θ=laplaceExponent c 0 ρ θ+v^2*(Real.exp (-(σ/v)*θ)-1+(σ/v)*θ) := by
  classical
  intro η
  let M : Measure ℝ := if σ=0 then 0 else ENNReal.ofReal (v^2) • Measure.dirac (-(σ/v))
  change IsFiniteMeasure (ρ+M) ∧ _ 
  have hM : IsFiniteMeasure M := by
    dsimp only [M]
    split_ifs
    · infer_instance
    · refine ⟨?_⟩
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  haveI : IsFiniteMeasure (ρ+M) := inferInstance
  have hA : M (Ici 0)=0 := by
    by_cases h : σ=0
    · simp [M,h]
    · have hn : -(σ/v)<0 := neg_neg_of_pos (div_pos (lt_of_le_of_ne hσ (Ne.symm h)) hv)
      simp [M,h,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici,hn.not_ge]
  have hη : η (Ici 0)=0 := by rw [show η=ρ+M from rfl,Measure.add_apply,hρ,hA,add_zero]
  haveI : IsFiniteMeasure η := inferInstanceAs (IsFiniteMeasure (ρ+M))
  have hνInt : (∫⁻ z,ENNReal.ofReal (min 1 (z^2)) ∂η)<⊤ := by
    refine (lintegral_mono (show (fun z : ℝ => ENNReal.ofReal (min 1 (z^2))) ≤ fun _ => 1
      from fun _ => ENNReal.ofReal_le_one.mpr (min_le_left _ _))).trans_lt ?_
    rw [lintegral_one]
    exact measure_lt_top _ _
  have hνBV : (∫⁻ z in Ioo (-1:ℝ) 0,ENNReal.ofReal |z| ∂η)<⊤ := by
    have H : ∀ᵐ z ∂η.restrict (Ioo (-1:ℝ) 0),ENNReal.ofReal |z| ≤ 1 :=
      (ae_restrict_mem measurableSet_Ioo).mono fun z hz =>
        ENNReal.ofReal_le_one.mpr (by rw [abs_of_neg hz.2]; linarith [hz.1])
    exact (lintegral_mono_ae H).trans_lt (by rw [lintegral_one]; exact measure_lt_top _ _)
  refine ⟨inferInstance,hη,hνInt,hνBV,?_,?_⟩
  · by_cases h : σ=0
    · simp [η,M,h]
    have ha : -(σ/v) ∈ Ioo (-1:ℝ) 0 :=
      ⟨by have hh : σ / v < 1 := (div_lt_iff₀ hv).mpr (by simpa using hlarge); linarith,
        neg_neg_of_pos (div_pos (lt_of_le_of_ne hσ (Ne.symm h)) hv)⟩
    have hη' : η.restrict (Ioo (-1:ℝ) 0) =
        ρ.restrict (Ioo (-1:ℝ) 0)+M.restrict (Ioo (-1:ℝ) 0) := by
      rw [show η=ρ+M from rfl,Measure.restrict_add]
    rw [hη']
    have hI (m : Measure ℝ) [IsFiniteMeasure m] :
        IntegrableOn (fun z : ℝ => z) (Ioo (-1:ℝ) 0) m := by
      apply (integrable_const (1:ℝ)).mono' measurable_id.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := m)] with z hz
      change ‖z‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_neg hz.2]
      linarith [hz.1]
    rw [integral_add_measure (hI ρ) (hI M)]
    have hMr : M.restrict (Ioo (-1:ℝ) 0)=M := by
      rw [show M=ENNReal.ofReal (v^2) • Measure.dirac (-(σ/v)) from if_neg h]
      rw [Measure.restrict_smul,restrict_dirac,if_pos ha]
    rw [hMr,show M=ENNReal.ofReal (v^2) • Measure.dirac (-(σ/v)) from if_neg h,integral_smul_measure,
      integral_dirac,ENNReal.toReal_ofReal (sq_nonneg v)]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro θ hθ
    by_cases h : σ=0
    · simp [η,M,h]
    let f (z : ℝ) := Real.exp (θ*z)-1-θ*z*(Ioo (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) z
    have hFm : Measurable f := by
      dsimp only [f]
      exact ((measurable_id.const_mul θ).exp.sub_const 1).sub
        ((measurable_id.const_mul θ).mul (measurable_const.indicator measurableSet_Ioo))
    have hI (m : Measure ℝ) [IsFiniteMeasure m] : IntegrableOn f (Iio 0) m := by
      apply (integrable_const (1+θ)).mono' hFm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Iio (μ := m)] with z hz
      have h0 : z<0 := hz
      have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ h0.le)
      rw [Real.norm_eq_abs]
      by_cases hZ : z ∈ Ioo (-1:ℝ) 1
      · have hl := mul_le_mul_of_nonneg_left hZ.1.le hθ
        have hu := mul_nonpos_of_nonneg_of_nonpos hθ h0.le
        dsimp only [f]
        rw [indicator_of_mem hZ,mul_one]
        exact abs_le.mpr ⟨by linarith [Real.exp_pos (θ*z)],by linarith⟩
      · dsimp only [f]; rw [indicator_of_notMem hZ,mul_zero,sub_zero]
        exact abs_le.mpr ⟨by linarith [Real.exp_pos (θ*z)],by linarith⟩
    have h0 : -(σ/v)<0 := neg_neg_of_pos (div_pos (lt_of_le_of_ne hσ (Ne.symm h)) hv)
    have hz : -(σ/v)∈Ioo (-1:ℝ) 1 := ⟨by
      have hh : σ / v < 1 := (div_lt_iff₀ hv).mpr (by simpa using hlarge); linarith,h0.trans zero_lt_one⟩
    have hMr : M.restrict (Iio 0)=M := by
      rw [show M=ENNReal.ofReal (v^2) • Measure.dirac (-(σ/v)) from if_neg h]
      rw [Measure.restrict_smul,restrict_dirac,if_pos (show -(σ/v)∈Iio 0 from h0)]
    unfold laplaceExponent
    change c*θ+0^2*θ^2/2+(∫ z in Iio 0,f z ∂η)=
      c*θ+0^2*θ^2/2+(∫ z in Iio 0,f z ∂ρ)+_
    rw [show η=ρ+M from rfl,Measure.restrict_add,integral_add_measure (hI ρ) (hI M),hMr,
      show M=ENNReal.ofReal (v^2) • Measure.dirac (-(σ/v)) from if_neg h,integral_smul_measure,
      integral_dirac,ENNReal.toReal_ofReal (sq_nonneg v)]
    dsimp only [f,smul_eq_mul]
    rw [indicator_of_mem hz,mul_one]
    ring_nf
