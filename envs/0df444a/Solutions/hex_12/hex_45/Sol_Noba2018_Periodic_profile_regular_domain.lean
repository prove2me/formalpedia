-- Prove2me | solution 1 for Noba2018.Periodic.profile_regular_domain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:52:38.571511+00:00
-- url     : https://prove2.me/submissions/8eb91730-3b5a-418c-aed0-a18ee2d1e9c5

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
import Theorems.hex_93.hex_96.Thm_Noba2018_Periodic_analytic_domain
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
import Theorems.hex_1d.hex_5e.Thm_Noba2018_Periodic_lemma5_4
import Theorems.hex_d8.hex_1d.Thm_Noba2018_Periodic_mixtureScoreIntegrable
import Theorems.hex_d5.hex_b5.Thm_Noba2018_Periodic_slopeNonnegativeFromScaleMixture
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Mathlib.Analysis.Calculus.Deriv.Slope
import Theorems.hex_c0.hex_0b.Thm_Noba2018_Periodic_Bridges_two_discount_scale_convolution
import Theorems.hex_15.hex_71.Thm_Noba2018_Periodic_lemma4_2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
import Theorems.hex_8e.hex_4d.Thm_Noba2018_Periodic_profilePositiveBarrierC1
import Theorems.hex_7f.hex_a5.Thm_Noba2018_Periodic_profileZeroBarrierC2
import Theorems.hex_6f.hex_a8.Thm_Noba2018_Periodic_nonnegativeFromProfileSlopes
import Theorems.hex_cb.hex_47.Thm_Noba2018_Periodic_profileBelowBarrierValue

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    (∀ b ≥ 0, ContinuousOn (profile L q r W V b) (Ici 0) ∧
      ContDiffOn ℝ 1 (profile L q r W V b) (Ioi 0)) ∧
    let b := candidate L q r W
    let f := profile L q r W V b
    KLP2012.SufficientlySmooth L f ∧
    (∀ x < 0, f x = 0) ∧
    (∀ x, 0 ≤ f x) ∧
    (∀ x > 0, L.GeneratorIntegrable f x) := by
  let θ := phi L (q+r)
  let b := candidate L q r W
  let f := profile L q r W V b
  let C := θ*g L q r W b
  have hK := Bridges.two_discount_scale_convolution L hL q r hq hr W V hW hV
  obtain ⟨_,⟨μ,hμ⟩,hWt,hVt,_,_,_,_,_⟩ := remark3_2 L hL q r hq hr W V hW hV hcm
  have hVs (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ V x :=
    (hVt.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)
  have he (j : ℕ) : EqOn (iteratedDeriv j W) (iteratedDerivWithin j W (Ioi 0)) (Ioi 0) :=
    (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm
  have hWd (j : ℕ) (_ : j ≤ 2) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t := by
    have H := (hWt.differentiableOn_iteratedDerivWithin (m:=j)
      (by simp) isOpen_Ioi.uniqueDiffOn).congr (he j)
    rw [iteratedDeriv_succ]
    exact ((H t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hWc (j : ℕ) (_ : j ≤ 3) : ContinuousOn (iteratedDeriv j W) (Ioi 0) :=
    (hWt.continuousOn_iteratedDerivWithin (m:=j) (by simp) isOpen_Ioi.uniqueDiffOn).congr (he j)
  have hV₂ : ContDiffOn ℝ 2 V (Ioi 0) := hVt.of_le (by simp)
  have hFC₀ : ContinuousOn (profile L q r W V 0) (Ici 0) ∧
      ContDiffOn ℝ 2 (profile L q r W V 0) (Ioi 0) := by
    have H := profileZeroBarrierC2 W V r (θ*g L q r W 0)
      hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV₂ hK
    have hEq : profile L q r W V 0 = (fun z =>
        r*(W z+r*Noba2018.Periodic.convolution W V 0 z-r*W 0*Wbar V z)/(θ*g L q r W 0)-
          r*Wdouble V z) := by
      funext z
      simp only [profile,sub_zero,θ]
    rw [hEq]
    exact H
  have hAll (a : ℝ) (ha : 0 ≤ a) : ContinuousOn (profile L q r W V a) (Ici 0) ∧
      ContDiffOn ℝ 1 (profile L q r W V a) (Ioi 0) := by
    rcases ha.eq_or_lt with he | hp
    · subst a
      exact ⟨hFC₀.1,hFC₀.2.of_le (by norm_num)⟩
    · exact profilePositiveBarrierC1 W V r (θ*g L q r W a) a hp hW.2.2.1 hW.2.2.2.1
        hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hVs hWd hWc
  refine ⟨hAll,?_⟩
  change KLP2012.SufficientlySmooth L f ∧ (∀ x < 0, f x = 0) ∧
    (∀ x, 0 ≤ f x) ∧ (∀ x > 0, L.GeneratorIntegrable f x)
  obtain ⟨hb,_,hPos,hZero⟩ := proposition4_1 L hL q r hq hr W V hW hV hcm
  have hC : 0 < C := (analytic_domain L hL q r hq hr W V hW hV hcm).2.2.2.2.2.1 b hb
  obtain ⟨hc,hc1⟩ := hAll b hb
  have h2 : ContDiffOn ℝ 2 f (Ioi 0) := by
    by_cases hz : b = 0
    · simpa only [f,hz] using hFC₀.2
    have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
    have hpos : hPositiveAtZero L q r W := by
      by_contra hn
      exact hz (hZero hn).1
    have H := lemma4_2 L hL q r hq hr W V hW hV hcm b hp (hPos hpos).2.2.1
    by_cases h : L.BoundedVariation
    · exact H.1 h
    · exact (H.2 h).of_le (by norm_num)
  have hS : KLP2012.SufficientlySmooth L f := ⟨fun _ => hc1,fun _ => h2⟩
  have hN (y : ℝ) (hy : y < 0) : f y = 0 := by
    change r*(W y+r*Noba2018.Periodic.convolution W V b y-r*W b*Wbar V (y-b))/C-r*Wdouble V (y-b)=0
    rw [profileBelowBarrierValue W V r C b y hV.1 (hy.le.trans hb),hW.1 y hy,mul_zero,zero_div]
  have hf0 : 0 ≤ f 0 := by
    change 0 ≤ r*(W 0+r*Noba2018.Periodic.convolution W V b 0-r*W b*Wbar V (0-b))/C-r*Wdouble V (0-b)
    rw [profileBelowBarrierValue W V r C b 0 hV.1 hb]
    exact div_nonneg (mul_nonneg hr.le (hW.2.1 0 le_rfl)) hC.le
  have hD (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ f x :=
    (hc1.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by norm_num)
  have hWM : Monotone W := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact hW.2.2.2.1 hx (hx.trans hxy) hxy
    · rw [hW.1 x (lt_of_not_ge hx)]
      by_cases hy : 0 ≤ y
      · exact hW.2.1 y hy
      · rw [hW.1 y (lt_of_not_ge hy)]
  have hLft (x : ℝ) (hx : 0 < x) (hxb : x < b) : 0 ≤ deriv f x := by
    have hd := ((hWt.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
    have hh := (hd.const_mul r).div_const C
    have hf := hh.congr_of_eventuallyEq (f₁ := f) (by
      filter_upwards [Iio_mem_nhds hxb] with y hy
      exact profileBelowBarrierValue W V r C b y hV.1 (show y < b from hy).le)
    rw [hf.deriv]
    exact div_nonneg (mul_nonneg hr.le hWM.deriv_nonneg) hC.le
  obtain ⟨hθ,_,_⟩ := Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  have hδ := (analytic_domain L hL q r hq hr W V hW hV hcm).2.2.1
  obtain ⟨hInv,_,hRep⟩ := lemma5_4 L hL q r hq hr W V hW hV hcm μ hμ
  letI : IsFiniteMeasure μ := hμ.1
  have hDW : IntervalIntegrable (deriv W) volume 0 b :=
    (hWM.monotoneOn (uIcc 0 b)).intervalIntegrable_deriv
  have hRgt (x : ℝ) (hx : b < x) : 0 ≤ deriv f x := by
    have H := mixtureScoreIntegrable μ (deriv W) r (W 0) C b x hb (hb.trans_lt hx) hx.le
      (measurable_deriv W) hDW (by simpa only [one_div] using hInv)
    have hInt : IntegrableOn (fun t => Real.exp (-t*x)*mixtureG L q r W t b) (Ioi 0) μ := by
      convert H using 1
      funext t
      dsimp [mixtureG,C,θ]
      ring
    exact slopeNonnegativeFromScaleMixture L q r W V μ b x hb hx.le hr hθ hδ hC
      (hW.2.1 0 le_rfl) hWM hInv hInt (hRep b hb x (hb.trans_lt hx) hx.le)
  refine ⟨hS,hN,nonnegativeFromProfileSlopes f b hb hf0 hc hD hN hLft hRgt,?_⟩
  exact Bridges.generatorIntegrableOfPositiveSmoothness L f hN hc hS

