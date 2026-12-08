-- Prove2me | solution 1 for Noba2018.Periodic.lemma5_4
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:42:33.99957+00:00
-- url     : https://prove2.me/submissions/03502f94-cfd2-40b8-b8b6-62ecf678f5b9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_c0.hex_0b.Thm_Noba2018_Periodic_Bridges_two_discount_scale_convolution
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_1a.hex_ad.Thm_Noba2018_Periodic_cmScaleMixtureInverseMoment
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Theorems.hex_c3.hex_b7.Thm_Noba2018_Periodic_profileRightDerivativeClosed
import Theorems.hex_2e.hex_eb.Thm_Noba2018_Periodic_tiltedEndpointCoefficient
import Theorems.hex_55.hex_f5.Thm_Noba2018_Periodic_scaleMixtureWindowIdentities
import Theorems.hex_c5.hex_7e.Thm_Noba2018_Periodic_mixtureDerivativeCancellation
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_86.hex_22.Thm_Noba2018_Periodic_profileAtPositiveBarrierSlope
import Theorems.hex_4f.hex_3a.Thm_Noba2018_Periodic_shiftedMixtureFubini

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- All of Lemma 5.4 from ordinary differentiability of the profile at a
positive barrier. The reciprocal-moment conclusion applies to every exact
scale mixture, not only to a chosen Stieltjes witness. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (μ : Measure ℝ) (hμ : ScaleMixture L (q+r) V μ) :
    IntegrableOn (fun t : ℝ => 1/t) (Ioi 0) μ ∧
    (∫ t in Ioi (0 : ℝ), 1/t ∂μ) < 1/(q+r) ∧
    ∀ b ≥ 0, ∀ x > 0, b ≤ x →
      deriv (profile L q r W V b) x =
        mixtureK L q r μ + r*(∫ t in Ioi (0 : ℝ),
          Real.exp (-t*x)*mixtureG L q r W t b ∂μ)/(phi L (q+r)*g L q r W b) := by
  let θ := phi L (q+r)
  let A := (deriv L.ψ θ)⁻¹
  letI : IsFiniteMeasure μ := hμ.1
  obtain ⟨hθ,hRθ,hDomθ⟩ := Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  obtain ⟨hδ,hInv,hI⟩ := cmScaleMixtureInverseMoment L (q+r) (add_pos hq hr) V hV hcm
    hθ hRθ.1.2 (fun s hs => (hDomθ s (hθ.trans hs).le).1 hs) μ hμ
  have hInvLt : (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) < (q+r)⁻¹ := by
    rw [hI]
    exact sub_lt_self _ (inv_pos.mpr (mul_pos hθ hδ))
  obtain ⟨_,_,hWreg,_,_,_,_,_,_⟩ := remark3_2 L hL q r hq hr W V hW hV hcm
  have hVμ (x : ℝ) (hx : 0 < x) : V x = A*Real.exp (θ*x)-
      ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ := by
    rw [hμ.2.2 x hx]
    dsimp [A,θ]
    ring
  have hVcurve := laplaceMixtureCurve μ A θ V hVμ
  have hWone : ContDiffOn ℝ 1 W (Ioi 0) := hWreg.of_le le_top
  have hWder (x : ℝ) (hx : 0 < x) : HasDerivAt W (deriv W x) x :=
    ((hWone.differentiableOn_one x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hVder (x : ℝ) (hx : 0 < x) : HasDerivAt V (deriv V x) x := by
    simpa using hVcurve.2 0 x hx
  have hV'c : ContinuousOn (deriv V) (Ioi 0) := by
    intro x hx
    simpa only [iteratedDeriv_one] using (hVcurve.2 1 x hx).continuousAt.continuousWithinAt
  have hMono (F : ℝ → ℝ) (hn : ∀ y < 0, F y = 0) (hp : ∀ y ≥ 0, 0 ≤ F y)
      (hm : MonotoneOn F (Ici 0)) : Monotone F := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact hm ha (ha.trans hab) hab
    · rw [hn a (lt_of_not_ge ha)]
      by_cases hb : 0 ≤ b
      · exact hp b hb
      · rw [hn b (lt_of_not_ge hb)]
  have hWM := hMono W hW.1 hW.2.1 hW.2.2.2.1
  have hVM := hMono V hV.1 hV.2.1 hV.2.2.2.1
  have hPrim := Bridges.scalePrimitiveDerivatives V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hK := Bridges.two_discount_scale_convolution L hL q r hq hr W V hW hV
  refine ⟨by simpa only [one_div] using hInv, by simpa only [one_div] using hInvLt,?_⟩
  intro b hb x hx hbx
  let C := θ*g L q r W b
  let P (t : ℝ) := ∫ u in (0 : ℝ)..b, Real.exp (u*t)*deriv W u
  let I := ∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*deriv W u
  have hC : 0 < C := mul_pos hθ ((resolvent L hL q r hq hr W V hW hV).2.2.2.2 b hb)
  obtain ⟨hDI,hCoef⟩ := tiltedEndpointCoefficient L q r W b hb hθ hRθ.1.2
    hW.2.2.1 hWder (fun x _ => hWM.deriv_nonneg)
  have hAt (hp : 0 < b) : DifferentiableAt ℝ (profile L q r W V b) b :=
    (profileAtPositiveBarrierSlope W V r C b hp hW.2.2.1 hV.2.2.1
      hW.2.2.2.1 hV.2.2.2.1 hV.2.1 hV.1 (hWder b hp).differentiableAt).differentiableAt
  have hFd := profileRightDerivativeClosed W V (deriv W) (deriv V) r C b hb hWM.measurable hVM.measurable
    (measurable_deriv W) (measurable_deriv V) hW.2.2.1 hV.2.2.1 hV'c hWder hVder hDI hK
    hPrim.1 (fun t ht => hPrim.2.1 t ht.ne') (fun t _ => hPrim.2.2 t) hAt x hx hbx
  have hWindows := scaleMixtureWindowIdentities μ V A θ hθ.ne' hVμ hInv
  have hJW := hWindows.1 (deriv W) (measurable_deriv W) b x hb hbx hDI
  have hJ := (shiftedMixtureFubini μ (deriv W) (measurable_deriv W) b x hb hbx hDI).1
  have hBB := hWindows.2 (x-b) (sub_nonneg.mpr hbx)
  have hV1 : deriv V x = A*Real.exp (θ*x)*θ + ∫ t in Ioi (0 : ℝ), t*Real.exp (-x*t) ∂μ := by
    have H := hVcurve.1 1 x hx
    simp only [iteratedDeriv_one,pow_one,neg_one_mul,sub_neg_eq_add] at H
    rw [H]
    ring
  have hθn : θ ≠ 0 := hθ.ne'
  obtain ⟨_,hCancel⟩ :=
    mixtureDerivativeCancellation μ P A θ r C (W 0) I b x hx hbx hθn hC.ne' hInv hJ hCoef
  have hG : (fun t => mixtureG L q r W t b) =
      fun t => t+r*W 0+r*P t-Real.exp (t*b)*C/t := by
    funext t
    unfold mixtureG
    dsimp [P,C,θ]
    ring
  have hGe (t : ℝ) := congrFun hG t
  simp_rw [hGe]
  have hKm : mixtureK L q r μ = r*(A/θ+∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) := by
    unfold mixtureK
    simp only [one_div]
    congr 2
    change (θ*deriv L.ψ θ)⁻¹ = (deriv L.ψ θ)⁻¹/θ
    have hδn : deriv L.ψ θ ≠ 0 := hδ.ne'
    field_simp [hθn,hδn]
  change deriv (profile L q r W V b) x = mixtureK L q r μ + r*(∫ t in Ioi (0 : ℝ),
    Real.exp (-t*x)*(t+r*W 0+r*P t-Real.exp (t*b)*C/t) ∂μ)/C
  change deriv (profile L q r W V b) x = _ at hFd
  rw [hFd,hV1,hVμ x hx,hJW,show Wbar V (x-b) = _ from hBB,hKm]
  exact hCancel

#print axioms solution
