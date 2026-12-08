-- Prove2me | solution 1 for Noba2018.Periodic.lemma6_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:44:47.924308+00:00
-- url     : https://prove2.me/submissions/8fa642d2-e58c-4256-9e85-0087ca179859

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_d5.hex_cf.Thm_AvramDividend_Classical_scaleFunction_derivZeroPlus_nonneg
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Theorems.hex_22.hex_e8.Thm_Noba2018_Periodic_laplaceMixtureWeightedTails
import Theorems.hex_7e.hex_16.Thm_Noba2018_Periodic_curvatureFromLaplaceMixture
import Theorems.hex_87.hex_88.Thm_Noba2018_Periodic_smoothFitFromMixture
import Theorems.hex_f6.hex_32.Thm_Noba2018_Periodic_originThresholdFromShape
import Theorems.hex_33.hex_0c.Thm_Noba2018_Periodic_candidateFromSmoothFitShape
import Theorems.hex_58.hex_be.Thm_Noba2018_Periodic_candidateParameterSupLimits
import Theorems.hex_c5.hex_88.Thm_Noba2018_Periodic_rootParameterLimits
import Theorems.hex_23.hex_cf.Thm_Noba2018_Periodic_smoothFitZeroRateLimit
import Theorems.hex_8e.hex_c6.Thm_Noba2018_Periodic_finiteSlopeZeroAtSmallRate
import Theorems.hex_1a.hex_a1.Thm_Noba2018_Periodic_positiveLaplaceTailDecay
import Theorems.hex_5f.hex_1c.Thm_Noba2018_Periodic_normalizedSmoothFitShape
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

private theorem lemma61FromShapeLocal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hroot : ∀ p > 0, 0 < phi L p ∧ L.ψ (phi L p) = p ∧
      ∀ a ≥ 0, (phi L p < a ↔ p < L.ψ a))
    (hD : ∀ y > 0, HasDerivAt (iteratedDeriv 2 W) (iteratedDeriv 3 W y) y)
    (h3 : ∀ y > 0, 0 < iteratedDeriv 3 W y)
    (h2left : ∀ y, 0 < y → y < classicalBarrier W → iteratedDeriv 2 W y < 0)
    (h2right : ∀ y > classicalBarrier W, 0 < iteratedDeriv 2 W y)
    (hI2 : ∀ r > 0, ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) (Ioi b))
    (hI3 : ∀ r > 0, ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 3 W y) (Ioi b))
    (hh : ∀ r > 0, (∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b ∧
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y)) ∧
      Tendsto (h L q r W) atTop (𝓝 0))
    (hs : 0 ≤ derivZeroPlus W)
    (hThreshold : ∀ r > 0, (hPositiveAtZero L q r W ↔ ∃ b > 0, 0 < h L q r W b)) :
    MonotoneOn (fun r => candidate L q r W) (Ioi 0) ∧
    Tendsto (fun r => candidate L q r W) atTop (𝓝 (classicalBarrier W)) ∧
    (derivZeroPlus W < ⊤ → ∀ᶠ r in 𝓝[>] (0 : ℝ), candidate L q r W = 0) ∧
    (derivZeroPlus W = ⊤ → Tendsto (fun r => candidate L q r W)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  let θ (r : ℝ) := phi L (q+r)
  let c := classicalBarrier W
  let K (b s : ℝ) := ∫ y in Ioi b, Real.exp (-s*(y-b))*iteratedDeriv 3 W y
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hθ (r : ℝ) (hr : 0 < r) := hroot (q+r) (add_pos hq hr)
  obtain ⟨hθm,hθTop,hθ0⟩ := rootParameterLimits L.ψ (phi L) q hq hroot
  have hshape (r : ℝ) (hr : 0 < r) := candidateFromSmoothFitShape (h L q r W) c hc
    (fun x hx => ((hh r hr).1 x hx).1.continuousAt.continuousWithinAt)
    (fun x hx hxc => by
      rw [((hh r hr).1 x hx).1.deriv]
      exact mul_neg_of_pos_of_neg (mul_pos hr (Real.exp_pos _)) (h2left x hx hxc))
    (fun x hcx => by
      rw [((hh r hr).1 x (hc.trans_lt hcx)).1.deriv]
      exact mul_pos (mul_pos hr (Real.exp_pos _)) (h2right x hcx)) (hh r hr).2
  have hnorm (r : ℝ) (hr : 0 < r) (b : ℝ) (hb : 0 < b) :
      (θ r/r*Real.exp (θ r*b))*h L q r W b = -(iteratedDeriv 2 W b+K b (θ r)) :=
    normalizedSmoothFitShape L q r hr W (hθ r hr).1 hD h3 h2right
      (hI2 r hr) (hI3 r hr) (fun x hx => ((hh r hr).1 x hx).2) b hb
  have hsign (r : ℝ) (hr : 0 < r) (b : ℝ) (hb : 0 < b) :
      0 ≤ h L q r W b ↔ 0 ≤ -(iteratedDeriv 2 W b+K b (θ r)) := by
    rw [← hnorm r hr b hb]
    exact (mul_nonneg_iff_of_pos_left (mul_pos (div_pos (hθ r hr).1 hr) (Real.exp_pos _))).symm
  have hKin (r : ℝ) (hr : 0 < r) (b : ℝ) (hb : 0 < b) :
      IntegrableOn (fun y => Real.exp (-θ r*(y-b))*iteratedDeriv 3 W y) (Ioi b) := by
    have he (y : ℝ) : Real.exp (-θ r*(y-b)) = Real.exp (θ r*b)*Real.exp (-θ r*y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simpa only [he, mul_assoc, θ, IntegrableOn] using (hI3 r hr b hb).const_mul (Real.exp (θ r*b))
  have hKmono (r : ℝ) (hr : 0 < r) (b : ℝ) (hb : 0 < b) :=
    (positiveLaplaceTailDecay volume (iteratedDeriv 3 W) b (θ r)
      (fun y hy => (h3 y (hb.trans hy)).le) (hKin r hr b hb)).1
  have hKTop (b : ℝ) (hb : 0 < b) : Tendsto (fun r => K b (θ r)) atTop (𝓝 0) :=
    (positiveLaplaceTailDecay volume (iteratedDeriv 3 W) b (θ 1)
      (fun y hy => (h3 y (hb.trans hy)).le) (hKin 1 zero_lt_one b hb)).2.comp hθTop
  have hbound (r : ℝ) (hr : 0 < r) :
      ∀ x ∈ insert 0 {x : ℝ | 0 < x ∧ 0 ≤ h L q r W x}, x ≤ c := by
    rintro x (rfl | ⟨hx,hhx⟩)
    · exact hc
    · by_contra! hcx
      have hp : 0 ≤ K x (θ r) := by
        apply setIntegral_nonneg measurableSet_Ioi
        intro y hy
        exact mul_nonneg (Real.exp_pos _).le (h3 y (hx.trans hy)).le
      have hs := (hsign r hr x hx).1 hhx
      linarith [h2right x hcx]
  have hmono (b : ℝ) (hb : 0 < b) (r : ℝ) (hr : 0 < r) (s : ℝ) (hrs : r ≤ s)
      (hhr : 0 ≤ h L q r W b) : 0 ≤ h L q s W b := by
    have hs := hr.trans_le hrs
    have hθrs : θ r ≤ θ s := hθm.monotoneOn (mem_Ici.mpr hr.le) (mem_Ici.mpr hs.le) hrs
    have hKrs : K b (θ s) ≤ K b (θ r) :=
      hKmono r hr b hb (mem_Ici.mpr le_rfl) (mem_Ici.mpr hθrs) hθrs
    apply (hsign s hs b hb).2
    linarith [(hsign r hr b hb).1 hhr]
  have hlarge (b : ℝ) (hb : 0 < b) (hbc : b < c) : ∀ᶠ r in atTop, 0 ≤ h L q r W b := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (hKTop b hb).eventually (Iio_mem_nhds (neg_pos.mpr (h2left b hb hbc)))] with r hr hKlt
    apply (hsign r hr b hb).2
    have hp : K b (θ r) < -iteratedDeriv 2 W b := hKlt
    linarith
  have hsmall (b : ℝ) (hb : 0 < b) : ∀ᶠ r in 𝓝[>] (0 : ℝ), h L q r W b < 0 :=
    (smoothFitZeroRateLimit L q W hW.2.2.1 (fun r hr => (hθ r hr).2.1) hθ0 b hb).eventually
      (Iio_mem_nhds (neg_neg_of_pos (pow_pos (hroot q hq).1 2)))
  have hinterval (r : ℝ) (hr : 0 < r) (b : ℝ) (hb : 0 < b)
      (hbc : b < candidate L q r W) : 0 ≤ h L q r W b := by
    by_cases hpos : ∃ x > 0, 0 < h L q r W x
    · exact ((hshape r hr).2.2.1 hpos).2.2.2 b hb |>.2 hbc.le
    · have hzero : candidate L q r W = 0 := ((hshape r hr).2.2.2 hpos).1
      rw [hzero] at hbc
      exact False.elim (hb.not_gt hbc)
  obtain ⟨hm,hTop,h0⟩ := candidateParameterSupLimits
    (fun r => h L q r W) c hbound hmono hlarge hsmall hinterval
  exact ⟨hm,hTop,fun hfin => finiteSlopeZeroAtSmallRate L q W hs hfin (hroot q hq).1 hθ0
    (fun r hr hnot => ((hshape r hr).2.2.2 (fun h => hnot ((hThreshold r hr).2 h))).1),fun _ => h0⟩


private theorem lemma61FromScaleMixtureLocal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hroot : ∀ p > 0, 0 < phi L p ∧ L.ψ (phi L p) = p ∧
      ∀ a ≥ 0, (phi L p < a ↔ p < L.ψ a))
    (hδ : 0 < deriv L.ψ (phi L q)) (μ : Measure ℝ) (hμ : ScaleMixture L q W μ) :
    MonotoneOn (fun r => candidate L q r W) (Ioi 0) ∧
    Tendsto (fun r => candidate L q r W) atTop (𝓝 (classicalBarrier W)) ∧
    (derivZeroPlus W < ⊤ → ∀ᶠ r in 𝓝[>] (0 : ℝ), candidate L q r W = 0) ∧
    (derivZeroPlus W = ⊤ → Tendsto (fun r => candidate L q r W)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  let α := phi L q
  let A := (deriv L.ψ α)⁻¹
  letI : IsFiniteMeasure μ := hμ.1
  have hμ' (x : ℝ) (hx : 0 < x) :
      W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ := by
    rw [hμ.2.2 x hx]
    dsimp [A,α]
    ring
  have hd := (laplaceMixtureCurve μ A α W hμ').2
  obtain ⟨h3,_,h2l,h2r⟩ := curvatureFromLaplaceMixture μ A α W (inv_pos.mpr hδ) (hroot q hq).1 hμ'
  have hrt (r : ℝ) (hr : 0 < r) := hroot (q+r) (add_pos hq hr)
  have hlt (r : ℝ) (hr : 0 < r) : α < phi L (q+r) :=
    ((hroot q hq).2.2 _ (hrt r hr).1.le).mpr (by rw [(hrt r hr).2.1]; linarith)
  have hI (r : ℝ) (hr : 0 < r) :=
    laplaceMixtureWeightedTails μ A α (phi L (q+r)) W (hlt r hr) (hrt r hr).1 hμ'
  have hh (r : ℝ) (hr : 0 < r) :=
    smoothFitFromMixture L q r hr W hW (hrt r hr).1 (hlt r hr) (hrt r hr).2.1 μ hμ
  exact lemma61FromShapeLocal L q hq W hW hroot (hd 2) h3 h2l h2r (fun r hr => hI r hr 2)
    (fun r hr => hI r hr 3) hh (scaleFunction_derivZeroPlus_nonneg L q W hW)
    (fun r hr => originThresholdFromShape L q r hr W hW.2.2.1 (hrt r hr).2.1
      (fun b hb => ((hh r hr).1 b hb).1) h2l h2r (hh r hr).2)


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    MonotoneOn (fun r => candidate L q r W) (Ioi 0) ∧
    Tendsto (fun r => candidate L q r W) atTop (𝓝 (classicalBarrier W)) ∧
    (derivZeroPlus W < ⊤ → ∀ᶠ r in 𝓝[>] (0 : ℝ), candidate L q r W = 0) ∧
    (derivZeroPlus W = ⊤ → Tendsto (fun r => candidate L q r W)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  have hR (p : ℝ) (hp : 0 < p) : 0 < phi L p ∧ L.ψ (phi L p) = p ∧
      ∀ a ≥ 0, (phi L p < a ↔ p < L.ψ a) := by
    obtain ⟨hα,hRoot,hDom⟩ := Bridges.positive_root_and_scale_transform_domain L hL p hp
    exact ⟨hα,hRoot.1.2,hDom⟩
  obtain ⟨hα,hroot,hdom⟩ := hR q hq
  obtain ⟨hδ,μ,hμ,_,_⟩ := cmScaleMixture L q hq W hW hcm hα hroot
    (fun s hs => (hdom s (hα.trans hs).le).1 hs)
  exact lemma61FromScaleMixtureLocal L q hq W hW hR hδ μ hμ
