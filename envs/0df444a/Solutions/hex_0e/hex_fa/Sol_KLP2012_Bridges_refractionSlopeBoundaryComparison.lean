-- Prove2me | solution 1 for KLP2012.Bridges.refractionSlopeBoundaryComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:13:53.077635+00:00
-- url     : https://prove2.me/submissions/87ee5f4a-4a43-466d-aa91-7c26272951a1

import Mathlib
import Theorems.hex_e9.hex_f3.Thm_KLP2012_Bridges_signedLaplaceBoundaryTransfer
import Theorems.hex_56.hex_f2.Thm_KLP2012_Bridges_signedSpectralDifferentiation
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (v G g : ℝ → ℝ) (b c : ℝ)
    (hm : Measurable G) (hg : AntitoneOn g (Ioi (0:ℝ)))
    (hG : ∀ t>0,G t=t*g t)
    (hI : ∀ x>b, IntegrableOn (fun t=>Real.exp (-x*t)*G t) (Ioi (0:ℝ)) μ)
    (hJ : ∀ x>b, IntegrableOn (fun t=>t*(Real.exp (-x*t)*G t)) (Ioi (0:ℝ)) μ)
    (hV : ∀ x>b,deriv v x=∫ t in Ioi (0:ℝ),Real.exp (-x*t)*G t ∂μ)
    (hc : c≤0)
    (hlim : Tendsto (deriv (deriv v)) (𝓝[>] b) (𝓝 c))
    (hB : Tendsto (deriv v) (𝓝[>] b) (𝓝 1)) :
    ∀ x>b,deriv v x≤1 := by
  let L (x : ℝ) := ∫ t in Ioi (0:ℝ),Real.exp (-x*t)*(t^2*g t) ∂μ
  have hF (x : ℝ) (hx : b<x) : HasDerivAt (deriv v) (-(L x)) x := by
    have h := KLP2012.Bridges.signedSpectralDifferentiation μ G hm b hI hJ x hx
    have H := h.congr_of_eventuallyEq (show deriv v =ᶠ[𝓝 x]
      (fun y=>∫ t in Ioi (0:ℝ),Real.exp (-y*t)*G t ∂μ) from by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hV y hy)
    have he : L x=∫ t in Ioi (0:ℝ),t*(Real.exp (-x*t)*G t) ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [hG t ht]
      ring
    rw [he]
    exact H
  have hLi (x : ℝ) (hx : b<x) :
      IntegrableOn (fun t=>Real.exp (-x*t)*(t^2*g t)) (Ioi (0:ℝ)) μ := by
    apply (hJ x hx).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ:=μ)] with t ht
    rw [hG t ht]
    ring
  have hLL : Tendsto L (𝓝[>] b) (𝓝 (-c)) := by
    refine hlim.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hF x hx).deriv,neg_neg]
  have hLN := KLP2012.Bridges.signedLaplaceBoundaryTransfer μ g (fun t=>t^2) b
    (fun t _=>sq_nonneg t) hg hLi (-c) (neg_nonneg.mpr hc) hLL
  have hA : AntitoneOn (deriv v) (Ioi b) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi b) (fun x hx=>(hF x hx).continuousAt.continuousWithinAt)
      (fun x hx=> (hF x (by simpa using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx=>by
        rw [(hF x (by simpa using hx)).deriv]
        exact neg_nonpos.mpr (hLN x (by simpa using hx)))
  intro x hx
  haveI : NeBot (𝓝[>] b) := nhdsWithin_Ioi_neBot le_rfl
  apply ge_of_tendsto hB
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy hyx
  exact hA hy hx (mem_Iio.mp hyx).le
