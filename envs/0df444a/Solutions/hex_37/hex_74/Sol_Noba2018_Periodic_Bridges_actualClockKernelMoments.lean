-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actualClockKernelMoments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:57:21.52786+00:00
-- url     : https://prove2.me/submissions/63d36621-10e1-4e1a-84f3-da1b45549550

import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_87.hex_3e.Thm_Noba2018_Periodic_Bridges_halfline_killed_resolvent_transfer
import Theorems.hex_82.hex_d6.Thm_Noba2018_Periodic_Bridges_resolventProductLaw
import Theorems.hex_20.hex_ad.Thm_Noba2018_Periodic_Bridges_killedClockMeasurableSupport
import Theorems.hex_96.hex_0a.Thm_Noba2018_Periodic_Bridges_shiftedScaleLaplaceIntegrable
import Theorems.hex_39.hex_23.Thm_Noba2018_Periodic_Bridges_scaleFunctionGlobalMonotone
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
import Theorems.hex_67.hex_e9.Thm_Noba2018_Periodic_Bridges_resolvent_kernel_payoff_split
import Theorems.hex_7d.hex_9d.Thm_Noba2018_Periodic_Bridges_bochner_density_moment
import Theorems.hex_a5.hex_fc.Thm_Noba2018_Periodic_Bridges_arrivalLinearDiscountTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Theorems.hex_0b.hex_0d.Thm_LoeffenRenaud2010_Bridges_scale_window_triangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section

private theorem windowMoments (V W : ℝ → ℝ) (b x : ℝ) (hbx : b ≤ x)
    (hV : ContinuousOn V (Ici 0)) :
    let y := x-b
    (∫ z in (0:ℝ)..y, V (y-z)) = Wbar V y ∧
    (∫ z in (0:ℝ)..y, V (y-z)*z) = Wdouble V y ∧
    (∫ z in (0:ℝ)..y, V (y-z)*W (b+z)) = Noba2018.Periodic.convolution W V b x := by
  let y := x-b
  have hy : 0 ≤ y := sub_nonneg.mpr hbx
  refine ⟨?_,?_,?_⟩
  · have H := intervalIntegral.integral_comp_sub_left (a := 0) (b := y) V y
    simpa [Wbar] using H
  · have H := intervalIntegral.integral_comp_sub_left (a := 0) (b := y)
      (fun z => (y-z)*V z) y
    simp only [sub_self,sub_zero] at H
    change (∫ z in (0:ℝ)..y, V (y-z)*z) =
      (∫ z in (0:ℝ)..y, ∫ t in (0:ℝ)..z, V t)
    rw [LoeffenRenaud2010.Bridges.scale_window_triangle V y hy hV,← H]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp
    ring
  · rcases hbx.eq_or_lt with he|h
    · simp [← he, y,Noba2018.Periodic.convolution]
    · rw [Noba2018.Periodic.convolution,if_neg (not_le_of_gt h)]
      have H := intervalIntegral.integral_comp_sub_left (a := 0) (b := y)
        (fun z => V z*W (x-z)) y
      simp only [sub_self,sub_zero] at H
      change (∫ z in (0:ℝ)..y, V (y-z)*W (b+z)) = ∫ z in (0:ℝ)..y, V z*W (x-z)
      rw [← H]
      apply intervalIntegral.integral_congr
      intro z _
      have hh : x-(y-z) = b+z := by dsimp [y]; ring
      dsimp only
      rw [hh]

private theorem kernelMoments {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (hr : 0 < r) (W V : ℝ → ℝ) (b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x)
    (hθ : 0 < phi L (q+r)) (hVneg : ∀ t < 0, V t = 0)
    (hVm : Measurable V) (hV : ContinuousOn V (Ici 0)) (hW : ContinuousOn W (Ici 0))
    (hWexp : IntegrableOn (fun z : ℝ => Real.exp (-phi L (q+r)*z)*W (b+z)) (Ioi 0))
    (hZ : Ztilt L q r W b = r*(∫ z in Ioi (0:ℝ), Real.exp (-phi L (q+r)*z)*W (b+z)))
    (hNon : ∀ z ≥ 0, 0 ≤ Real.exp (-phi L (q+r)*z)*V (x-b)-V (x-b-z)) :
    let θ := phi L (q+r)
    let y := x-b
    let d (z : ℝ) := Real.exp (-θ*z)*V y - V (y-z)
    let K := ENNReal.ofReal r • (volume.restrict (Ici 0)).withDensity (fun z => ENNReal.ofReal (d z))
    (K.real univ = r*(V y/θ-Wbar V y)) ∧
    (Integrable id K ∧ (∫ z, z ∂K) = r*(V y/θ^2-Wdouble V y)) ∧
    (Integrable (fun z => W (b+z)) K ∧ (∫ z, W (b+z) ∂K) =
      V y*Ztilt L q r W b-r*Noba2018.Periodic.convolution W V b x) := by
  let θ := phi L (q+r)
  let y := x-b
  let d (z : ℝ) := Real.exp (-θ*z)*V y - V (y-z)
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let K := ENNReal.ofReal r • μ.withDensity (fun z => ENNReal.ofReal (d z))
  have hy : 0 ≤ y := sub_nonneg.mpr hbx
  have hd : Measurable d := ((measurable_const.mul measurable_id).exp.mul_const (V y)).sub
    (hVm.comp (measurable_const.sub measurable_id))
  have hn : ∀ᵐ z ∂μ, 0 ≤ d z := (ae_restrict_mem measurableSet_Ici).mono (fun z hz => hNon z hz)
  have HM (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
      (hT : IntegrableOn (fun z : ℝ => Real.exp (-θ*z)*f z) (Ioi 0)) :
      Integrable f K ∧ (∫ z, f z ∂K) =
        r*(V y*(∫ z in Ioi (0:ℝ), Real.exp (-θ*z)*f z) - ∫ z in (0:ℝ)..y, V (y-z)*f z) := by
    obtain ⟨hI,hE⟩ := Noba2018.Periodic.Bridges.resolvent_kernel_payoff_split V f θ y hy hVneg hV hf hT
    have H := Noba2018.Periodic.Bridges.bochner_density_moment μ d f hd hn r hr.le hI
    exact ⟨H.1,H.2.trans (congrArg (r*·) hE)⟩
  obtain ⟨h0,h1,hWc⟩ := windowMoments V W b x hbx hV
  have he : IntegrableOn (fun z : ℝ => Real.exp (-θ*z)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0
  have heq : (∫ z in Ioi (0:ℝ), Real.exp (-θ*z)) = θ⁻¹ := by
    simpa [div_eq_mul_inv] using integral_exp_mul_Ioi (neg_neg_of_pos hθ) 0
  have hC := HM (fun _ => 1) continuousOn_const (by simpa only [mul_one] using he)
  have hPay := Noba2018.Periodic.Bridges.arrivalLinearDiscountTail θ 0 hθ (le_refl 0)
  have hPayE (z : ℝ) (hz : z ∈ Ioi (0:ℝ)) :
      Real.exp (-θ*z)*max 0 (z-0) = Real.exp (-θ*z)*z := by
    rw [sub_zero, max_eq_right (show 0 ≤ z from (show 0 < z from hz).le)]
  have hLin : IntegrableOn (fun z : ℝ => Real.exp (-θ*z)*z) (Ioi 0) :=
    hPay.1.congr_fun hPayE measurableSet_Ioi
  have hLinE : (∫ z in Ioi (0:ℝ), Real.exp (-θ*z)*z) = θ⁻¹^2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hPayE,hPay.2]
    simp [one_div]
  have hM := HM id continuous_id.continuousOn hLin
  have hbW : ContinuousOn (fun z => W (b+z)) (Ici 0) :=
    hW.comp (continuous_const.add continuous_id).continuousOn (fun z hz => add_nonneg hb hz)
  have hQ := HM (fun z => W (b+z)) hbW hWexp
  change (K.real univ = _) ∧ (Integrable id K ∧ _) ∧ (Integrable (fun z => W (b+z)) K ∧ _)
  refine ⟨?_,⟨hM.1,?_⟩,⟨hQ.1,?_⟩⟩
  · change K.real univ = r*(V y/θ-Wbar V y)
    change (∫ z in (0:ℝ)..y, V (y-z)) = Wbar V y at h0
    have hh := hC.2
    simpa only [integral_const,smul_eq_mul,mul_one,heq,h0,div_eq_mul_inv] using hh
  · change (∫ z, z ∂K) = r*(V y/θ^2-Wdouble V y)
    change (∫ z in (0:ℝ)..y, V (y-z)*z) = Wdouble V y at h1
    have hh := hM.2
    simp only [id_eq,hLinE,h1] at hh
    simpa only [div_eq_mul_inv,inv_pow] using hh
  · rw [hQ.2,hWc,hZ]
    ring

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W) (hV : IsScaleFunction L (q+r) V)
    (b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x) :
    let θ := phi L (q+r)
    let y := x-b
    let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
    let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
    let M (y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    ((M y).real univ = r*(V y/θ-Wbar V y)) ∧
    ((∫ w, y+X w ∂M y) = r*(V y/θ^2-Wdouble V y)) ∧
    ((∫ w, W (x+X w) ∂M y) =
      V y*Ztilt L q r W b-r*Noba2018.Periodic.convolution W V b x) := by
  let θ := phi L (q+r)
  let y := x-b
  let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
  let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
  let M (y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
  let d (z : ℝ) := Real.exp (-θ*z)*V y - V (y-z)
  let K := ENNReal.ofReal r • (volume.restrict (Ici 0)).withDensity (fun z => ENNReal.ofReal (d z))
  have hy : 0 ≤ y := sub_nonneg.mpr hbx
  have H := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL (q+r) (by positivity)
  have hθ : 0 < θ := H.1
  have hqθ : q < L.ψ θ := by change q < L.ψ (phi L (q+r)); rw [H.2.1.1.2]; linarith
  have hInt : IntegrableOn (fun z : ℝ => Real.exp (-θ*z)*W z) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 θ hθ.le hqθ).1
  have hShift := Noba2018.Periodic.Bridges.shiftedScaleLaplaceIntegrable W θ b hb hInt
  have hZ := (Noba2018.Periodic.resolvent L hL q r hq hr W V hW hV).2.1 b
  obtain ⟨U,hU,hUden,hNon⟩ :=
    Noba2018.Periodic.Bridges.halfline_killed_resolvent_transfer L hL (q+r) (by positivity) V hV y hy
  let k (w : Ω × ℝ) := y+X w
  have hMap : (M y).map k = K := by
    have H := Noba2018.Periodic.Bridges.resolventProductLaw L q r y hr U hU
    rw [hUden] at H
    exact H
  have hX := (Noba2018.Periodic.Bridges.killedClockMeasurableSupport L q).1
  have hk : Measurable k := measurable_const.add hX
  have hVm := (Noba2018.Periodic.Bridges.scaleFunctionGlobalMonotone L (q+r) V hV).measurable
  have hWm := (Noba2018.Periodic.Bridges.scaleFunctionGlobalMonotone L q W hW).measurable
  obtain ⟨hC,hB,hH⟩ := kernelMoments L q r hr W V b x hb hbx
    hθ hV.1 hVm hV.2.2.1 hW.2.2.1 hShift hZ hNon
  have hM : ((M y).map k).real univ = (M y).real univ := by
    rw [Measure.real,Measure.real,Measure.map_apply hk MeasurableSet.univ,preimage_univ]
  refine ⟨?_,?_,?_⟩
  · rw [hMap] at hM
    exact hM.symm.trans hC
  · have H := integral_map (μ := M y) hk.aemeasurable (f := id) measurable_id.aestronglyMeasurable
    rw [hMap] at H
    exact H.symm.trans hB.2
  · have hm : Measurable (fun z => W (b+z)) := hWm.comp (measurable_const.add measurable_id)
    have H := integral_map (μ := M y) hk.aemeasurable hm.aestronglyMeasurable
    rw [hMap] at H
    have hF (w : Ω × ℝ) : W (b+k w) = W (x+X w) := by
      congr 1
      dsimp [k,y]
      ring
    simp_rw [hF] at H
    exact H.symm.trans hH.2
