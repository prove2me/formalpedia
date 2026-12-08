-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_primitive_jump_integral_right_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:48:16.955485+00:00
-- url     : https://prove2.me/submissions/2ebc9d28-6fe6-4b3d-b383-bc718132a170

import Theorems.hex_27.hex_a3.Thm_LoeffenRenaud2010_Bridges_integral_within_derivative_of_dominated_secants
import Theorems.hex_5c.hex_5e.Thm_LoeffenRenaud2010_Bridges_scale_primitive_right_derivative_everywhere
import Theorems.hex_5e.hex_21.Thm_LoeffenRenaud2010_Bridges_scale_primitive_kernel_right_derivative
import Theorems.hex_93.hex_92.Thm_LoeffenRenaud2010_Bridges_compensated_primitive_near_secant
import Theorems.hex_a9.hex_11.Thm_LoeffenRenaud2010_Bridges_compensated_primitive_uniform_linear_difference
import Theorems.hex_23.hex_cd.Thm_LoeffenRenaud2010_Bridges_finite_mean_far_negative_jump_envelope
import Theorems.hex_01.hex_2b.Thm_LoeffenRenaud2010_Bridges_scale_primitive_continuous_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν)
    (hC : ContDiffOn ℝ 1 W (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative W)
    (hi : ∀ t > 0, X.GeneratorIntegrable (LoeffenRenaud2010.integratedScale W) t)
    (x : ℝ) (hx : 0 < x) :
    HasDerivWithinAt
      (fun t => ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand
        (LoeffenRenaud2010.integratedScale W) t y ∂X.ν)
      (∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand W x y ∂X.ν) (Ici x) x := by
  let I := LoeffenRenaud2010.integratedScale W
  let μ := X.ν.restrict (Iio 0)
  let c := fun y : ℝ => y*(Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y
  let K := fun t y => I (t+y)-I t-c y*W t
  let a := x/2
  let b := x+1
  let δ := min (x/2) (1/2)
  have ha : 0 < a := by unfold a; positivity
  have hax : a ≤ x := by dsimp [a]; linarith
  have hxb : x < b := lt_add_one x
  have hab : a ≤ b := hax.trans hxb.le
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hWM : Monotone W := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · exact hW.2.2.2.1 hu (hu.trans huv) huv
    · rw [hW.1 u (lt_of_not_ge hu)]
      by_cases hv : 0 ≤ v
      · exact hW.2.1 v hv
      · rw [hW.1 v (lt_of_not_ge hv)]
  have hW0 (u : ℝ) : 0 ≤ W u := by
    by_cases hu : 0 ≤ u
    · exact hW.2.1 u hu
    · rw [hW.1 u (lt_of_not_ge hu)]
  have hI := (LoeffenRenaud2010.Bridges.scale_primitive_continuous_derivative W hW.2.2.1).2
  have hIR := LoeffenRenaud2010.Bridges.scale_primitive_right_derivative_everywhere W hWM hW.2.2.1 hW.1
  have hDW (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ W t :=
    ((hC.differentiableOn (by norm_num)) t ht).differentiableAt (Ioi_mem_nhds ht)
  obtain ⟨M,hM,hML⟩ := hLip a b ha hab
  let L := M*(b-a)+|deriv W x|
  have hL : 0 ≤ L := add_nonneg (mul_nonneg hM (sub_nonneg.mpr hab)) (abs_nonneg _)
  have hDWb (t : ℝ) (ht : t ∈ Icc a b) : |deriv W t| ≤ L := by
    have H := hML t ht x ⟨hax,hxb.le⟩
    have htx : |t-x| ≤ b-a := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have H' := H.trans (mul_le_mul_of_nonneg_left htx hM)
    have htri := abs_add_le (deriv W t-deriv W x) (deriv W x)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add_left H' _)
  have he (t : ℝ) (ht : 0 < t) (y : ℝ) :
      K t y = SpectrallyNegativeLevy.generatorIntegrand I t y := by
    unfold K SpectrallyNegativeLevy.generatorIntegrand
    rw [(hI t ht).deriv]
    unfold c
    ring
  have hKi (t : ℝ) (ht : 0 < t) : Integrable (K t) μ :=
    (hi t ht).congr (Eventually.of_forall fun y => (he t ht y).symm)
  have hset : Ici x \ {x} = Ioi x := by
    ext z
    simp [lt_iff_le_and_ne,ne_comm]
  let B := fun y => if -δ < y then M*y^2 else 2*W b+L
  have hBn : IntegrableOn B (Ioo (-δ) 0) X.ν := by
    have hmin : Integrable (fun y : ℝ => min 1 (y^2)) X.ν :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((measurable_const.min (measurable_id.pow_const (2 : ℕ)) (α := ℝ)).aestronglyMeasurable)
        (Eventually.of_forall (fun _ => le_min zero_le_one (sq_nonneg _)))).1 X.ν_integrable.ne
    refine ((hmin.const_mul M).integrableOn (s := Ioo (-δ) 0)).congr_fun ?_ measurableSet_Ioo
    intro y hy
    change M*min 1 (y^2) = B y
    have hy1 : -1 < y := by linarith [hy.1]
    rw [min_eq_right ((sq_lt_one_iff_abs_lt_one y).mpr (abs_lt.mpr ⟨hy1,hy.2.trans zero_lt_one⟩)).le]
    exact (if_pos hy.1).symm
  have hFin := (LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope
    X.ν δ hδ hδ1 X.ν_integrable hm).1
  have hBf : IntegrableOn B (Iic (-δ)) X.ν :=
    (integrableOn_const (C := 2*W b+L) hFin.ne).congr_fun
      (fun y hy => (if_neg (not_lt_of_ge hy)).symm) measurableSet_Iic
  have hU : Ioo (-δ) 0 ∪ Iic (-δ) = Iio 0 := by
    ext y
    simp only [mem_union,mem_Ioo,mem_Iic,mem_Iio]
    constructor
    · rintro (h|h)
      · exact h.2
      · exact h.trans_lt (neg_neg_of_pos hδ)
    · intro hy
      by_cases h : -δ < y
      · exact Or.inl ⟨h,hy⟩
      · exact Or.inr (le_of_not_gt h)
  have hBi : Integrable B μ := by
    change IntegrableOn B (Iio 0) X.ν
    rw [← hU]
    exact hBn.union hBf
  have hB : ∀ᶠ z in 𝓝[Ici x \ {x}] x, ∀ᵐ y ∂μ, ‖slope (fun t => K t y) x z‖ ≤ B y := by
    rw [hset]
    have hn : Iio b ∈ 𝓝[Ioi x] x := nhdsWithin_le_nhds (Iio_mem_nhds hxb)
    filter_upwards [self_mem_nhdsWithin,hn] with z hz hz'
    have hz0 : x < z := hz
    have hzb : z ≤ b := (mem_Iio.mp hz').le
    filter_upwards [ae_restrict_mem (μ := X.ν) (measurableSet_Iio (a := (0 : ℝ)))] with y hy
    have hy0 : y < 0 := hy
    by_cases hn : -δ < y
    · have hcy : c y = y := by
        have h1 : -1 < y := by linarith
        simp [c,show y ∈ Ioo (-1 : ℝ) 1 from ⟨h1,hy0.trans zero_lt_one⟩]
      have hlow : a ≤ x+y := by
        have hd : δ ≤ x/2 := min_le_left _ _
        dsimp [a]; linarith
      simpa only [K,B,if_pos hn,hcy] using
        LoeffenRenaud2010.Bridges.compensated_primitive_near_secant I W a b M x z y hM hz0 hy0 hlow hzb
          (fun t ht => hI t (ha.trans_le ht.1)) (fun t ht => hDW t (ha.trans_le ht.1)) hML
    · have hc : |c y| ≤ 1 := by
        by_cases hc : y ∈ Ioo (-1 : ℝ) 1
        · simpa [c,hc] using (abs_lt.mpr hc).le
        · simp [c,hc]
      have hsub : Icc x z ⊆ Ici (0 : ℝ) := fun _ h => hx.le.trans h.1
      simpa only [K,B,if_neg hn,I,LoeffenRenaud2010.integratedScale] using
        LoeffenRenaud2010.Bridges.compensated_primitive_uniform_linear_difference W hWM hW0 x z b L y (c y)
          hz0 hzb hy0.le (hW.2.2.1.mono hsub)
          (fun t ht => (hDW t (hx.trans ht.1)).differentiableWithinAt) hL
          (fun t ht => hDWb t ⟨hax.trans ht.1.le,ht.2.le.trans hzb⟩) hc
  have hDz : ∀ᵐ y ∂μ, HasDerivWithinAt (fun t => K t y)
        (SpectrallyNegativeLevy.generatorIntegrand W x y) (Ici x) x := by
    apply Eventually.of_forall
    intro y
    convert LoeffenRenaud2010.Bridges.scale_primitive_kernel_right_derivative I W hIR
      x y (c y) (deriv W x) (hDW x hx).hasDerivAt using 1
    unfold SpectrallyNegativeLevy.generatorIntegrand c
    ring
  have hiNear : ∀ᶠ z in 𝓝[Ici x \ {x}] x, Integrable (K z) μ := by
    rw [hset]
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hKi z (hx.trans hz)
  have hh := LoeffenRenaud2010.Bridges.integral_within_derivative_of_dominated_secants μ K
    (SpectrallyNegativeLevy.generatorIntegrand W x) B (Ici x) x (hKi x hx) hiNear hDz hBi hB
  apply hh.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin (s := Ici x) (a := x)] with z hz
    exact integral_congr_ae (Eventually.of_forall (fun y => (he z (hx.trans_le hz) y).symm))
  · exact integral_congr_ae (Eventually.of_forall (fun y => (he x hx y).symm))
