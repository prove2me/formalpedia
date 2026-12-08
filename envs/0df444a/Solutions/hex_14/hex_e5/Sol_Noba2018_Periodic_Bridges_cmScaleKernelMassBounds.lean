-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.cmScaleKernelMassBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:45:29.937361+00:00
-- url     : https://prove2.me/submissions/f2c5b612-033e-472d-8534-14ad5a3dc6e0

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_4f.hex_3a.Thm_Noba2018_Periodic_shiftedMixtureFubini
import Theorems.hex_d7.hex_69.Thm_Noba2018_Periodic_exponentialPrimitive
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem mixtureScalePrimitive (μ : Measure ℝ) [IsFiniteMeasure μ] (V : ℝ → ℝ)
    (A θ k : ℝ) (hθ : θ ≠ 0) (hk : 0 ≤ k)
    (hV : ∀ s > 0, V s = A*Real.exp (θ*s) -
      ∫ t in Ioi (0 : ℝ), Real.exp (-s*t) ∂μ)
    (hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ) :
    (∫ s in (0 : ℝ)..k, V s) = A*(Real.exp (θ*k)-1)/θ -
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) +
      (∫ t in Ioi (0 : ℝ), Real.exp (-k*t)*t⁻¹ ∂μ) := by
  let ν := μ.restrict (Ioi (0 : ℝ))
  have hν : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  let M (s : ℝ) := ∫ t, Real.exp (-s*t) ∂ν
  let Q (s : ℝ) := A*Real.exp (θ*s)
  obtain ⟨_,hSwap,hMI'⟩ :=
    shiftedMixtureFubini μ (fun _ => 1) measurable_const k k hk le_rfl (intervalIntegrable_const)
  have hMI : IntervalIntegrable M volume 0 k := by
    have H : IntervalIntegrable (fun s => M (k-s)) volume 0 k := by
      simpa only [M,ν,one_mul] using hMI'
    simpa only [sub_self,sub_zero,sub_sub_cancel] using (H.comp_sub_left k).symm
  have hSwap' : (∫ s in (0 : ℝ)..k, M s) =
      ∫ t, Real.exp (-t*k)*(∫ s in (0 : ℝ)..k, Real.exp (s*t)) ∂ν := by
    have H : (∫ s in (0 : ℝ)..k, M (k-s)) =
        ∫ t, Real.exp (-t*k)*(∫ s in (0 : ℝ)..k, Real.exp (s*t)) ∂ν := by
      simpa only [M,ν,one_mul,mul_one] using hSwap
    have hR := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := k) M k
    simpa only [sub_self,sub_zero,hR] using H
  have hM : (∫ s in (0 : ℝ)..k, M s) =
      (∫ t, t⁻¹ ∂ν) - (∫ t, Real.exp (-k*t)*t⁻¹ ∂ν) := by
    have hI : Integrable (fun t : ℝ => Real.exp (-k*t)*t⁻¹) ν := by
      refine hInv.mono' (by fun_prop) ?_
      filter_upwards [hν] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr ht.le))]
      exact mul_le_of_le_one_left (inv_nonneg.mpr ht.le)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht.le))
    rw [hSwap',← integral_sub hInv hI]
    apply integral_congr_ae
    filter_upwards [hν] with t ht
    have hh : (∫ s in (0 : ℝ)..k, Real.exp (s*t)) = (Real.exp (t*k)-1)/t := by
      simp_rw [mul_comm _ t]
      exact exponentialPrimitive t k ht.ne'
    rw [hh]
    have hex : Real.exp (-t*k)*Real.exp (t*k) = 1 := by rw [← Real.exp_add]; simp
    calc
      _ = Real.exp (-t*k)*Real.exp (t*k)*t⁻¹-Real.exp (-t*k)*t⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      _ = _ := by rw [hex,one_mul,show -t*k = -k*t by ring]
  have hQ : IntervalIntegrable Q volume 0 k := (by unfold Q; fun_prop : Continuous Q).intervalIntegrable 0 k
  have he : (∫ s in (0 : ℝ)..k, V s) = ∫ s in (0 : ℝ)..k, Q s-M s := by
    rw [intervalIntegral.integral_of_le hk,intervalIntegral.integral_of_le hk]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := k))] with s hs
    exact hV s hs.1
  rw [he,intervalIntegral.integral_sub hQ hMI,hM]
  unfold Q
  rw [intervalIntegral.integral_const_mul,exponentialPrimitive θ k hθ]
  ring


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (V : ℝ → ℝ) (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) (x : ℝ) (hx : 0 ≤ x) :
    let θ := phi L (q+r)
    r*(V 0/θ) ≤ r*(V x/θ-Wbar V x) ∧ r*(V x/θ-Wbar V x) ≤ r/(q+r) := by
  let θ := phi L (q+r)
  let C (y : ℝ) := r*(V y/θ-Wbar V y)
  obtain ⟨hθ,hRt,hDom⟩ :=
    Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  obtain ⟨_,μ,hμ,hInv,hI⟩ := cmScaleMixture L (q+r) (add_pos hq hr) V hV hcm hθ hRt.1.2
    (fun s hs => (hDom s (hθ.trans hs).le).1 hs)
  letI : IsFiniteMeasure μ := hμ.1
  let A := (deriv L.ψ θ)⁻¹
  let ν := μ.restrict (Ioi (0 : ℝ))
  have hν : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  let D (y t : ℝ) := Real.exp (-y*t)*(θ⁻¹+t⁻¹)
  have hD (y : ℝ) (hy : 0 ≤ y) : Integrable (D y) ν := by
    refine ((integrable_const θ⁻¹).add hInv).mono'
      (show Measurable (D y) by unfold D; fun_prop).aestronglyMeasurable ?_
    filter_upwards [hν] with t ht
    have H := add_nonneg (inv_nonneg.mpr hθ.le) (inv_nonneg.mpr ht.le)
    change ‖Real.exp (-y*t)*(θ⁻¹+t⁻¹)‖ ≤ θ⁻¹+t⁻¹
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) H)]
    exact mul_le_of_le_one_left H (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) ht.le))
  have hForm (y : ℝ) (hy : 0 < y) : V y = A*Real.exp (θ*y)-∫ t, Real.exp (-y*t) ∂ν := by
    rw [hμ.2.2 y hy]
    simp only [A,ν,θ,div_eq_mul_inv,mul_comm]
  have hC (y : ℝ) (hy : 0 < y) :
      C y = r/(q+r)-r*(∫ t, D y t ∂ν) := by
    have hExp : Integrable (fun t : ℝ => Real.exp (-y*t)) ν := by
      refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
      filter_upwards [hν] with t ht
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) ht.le)
    have hExpInv : Integrable (fun t : ℝ => Real.exp (-y*t)*t⁻¹) ν := by
      refine hInv.mono' (by fun_prop) ?_
      filter_upwards [hν] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr ht.le))]
      exact mul_le_of_le_one_left (inv_nonneg.mpr ht.le)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) ht.le))
    have hDel : (∫ t, D y t ∂ν) =
        (∫ t, Real.exp (-y*t) ∂ν)*θ⁻¹ + ∫ t, Real.exp (-y*t)*t⁻¹ ∂ν := by
      simp only [D,mul_add]
      rw [integral_add (hExp.mul_const _) hExpInv,integral_mul_const]
    have hP := mixtureScalePrimitive μ V A θ y hθ.ne' hy.le hForm hInv
    have hI' : (∫ t, t⁻¹ ∂ν) = (q+r)⁻¹ - θ⁻¹*A := by
      simpa only [ν,A,mul_inv_rev,mul_comm] using hI
    change r*(V y/θ-(∫ z in (0:ℝ)..y, V z)) = _
    rw [hP,hForm y hy,hDel,hI']
    simp only [div_eq_mul_inv]
    ring
  have hCmon (y z : ℝ) (hy : 0 < y) (hyz : y ≤ z) : C y ≤ C z := by
    rw [hC y hy,hC z (hy.trans_le hyz)]
    have H := integral_mono_ae (hD z (hy.le.trans hyz)) (hD y hy.le) (show D z ≤ᵐ[ν] D y by
      filter_upwards [hν] with t ht
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hyz) ht.le))
        (add_nonneg (inv_nonneg.mpr hθ.le) (inv_nonneg.mpr ht.le)))
    linarith [mul_le_mul_of_nonneg_left H hr.le]
  have hCup (y : ℝ) (hy : 0 < y) : C y ≤ r/(q+r) := by
    rw [hC y hy]
    have H : 0 ≤ ∫ t, D y t ∂ν := by
      apply integral_nonneg_of_ae
      filter_upwards [hν] with t ht
      exact mul_nonneg (Real.exp_nonneg _) (add_nonneg (inv_nonneg.mpr hθ.le) (inv_nonneg.mpr ht.le))
    exact sub_le_self _ (mul_nonneg hr.le H)
  have hVm : Monotone V := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact hV.2.2.2.1 ha (ha.trans hab) hab
    · rw [hV.1 a (lt_of_not_ge ha)]
      by_cases hb : 0 ≤ b
      · exact hV.2.1 b hb
      · rw [hV.1 b (lt_of_not_ge hb)]
  have hWbar : Continuous (Wbar V) := intervalIntegral.continuous_primitive
    (fun a b => hVm.intervalIntegrable (a := a) (b := b)) 0
  have hC0 : Tendsto C (𝓝[>] (0:ℝ)) (𝓝 (C 0)) := by
    have hV0 := (hV.2.2.1 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self))
    exact ((hV0.div_const θ).sub (hWbar.continuousAt.continuousWithinAt : ContinuousWithinAt (Wbar V) (Ioi 0) 0).tendsto).const_mul r
  have hbase : C 0 = r*(V 0/θ) := by simp [C,Wbar]
  change r*(V 0/θ) ≤ C x ∧ C x ≤ r/(q+r)
  rw [← hbase]
  rcases hx.eq_or_lt with he|hx'
  · subst x
    exact ⟨le_rfl, le_of_tendsto hC0 (by
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy
      exact hCup y hy)⟩
  · refine ⟨le_of_tendsto hC0 ?_,hCup x hx'⟩
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx')] with y hy hyx
    exact hCmon y x hy hyx.le
