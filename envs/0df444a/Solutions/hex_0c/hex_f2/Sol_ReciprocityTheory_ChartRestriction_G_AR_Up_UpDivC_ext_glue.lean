-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC.ext_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:10.29265+00:00
-- url     : https://prove2.me/submissions/604ca05f-1e20-453a-906c-908fc3192733

import Definitions.hex_03.hex_13.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtNull
import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ImportsAlt
import Definitions.hex_ae.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfB
import Definitions.hex_a1.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfC
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivC_dense_nonzero
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Set Filter
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC
theorem _root_.solution {U : Set (V n)} (hU : IsOpen U) (hUc : IsPreconnected U) {g : V n → ℂ}
    (hg : DifferentiableOn ℂ g U) (hg0 : ∃ z ∈ U, g z ≠ 0) {H : V n → ℂ}
    (hH : DifferentiableOn ℂ H (U ∩ {z | g z ≠ 0}))
    (hloc : ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U ∧
      IntegrableOn (fun y => ‖H y‖ ^ 2) (ball z r \ {y | g y = 0})) :
    ∃ H' : V n → ℂ, DifferentiableOn ℂ H' U ∧ EqOn H' H (U ∩ {z | g z ≠ 0}) := by
  classical
  choose! r hr hrU hint using hloc

  have hE : ∀ z ∈ U, ∃ E : V n → ℂ, DifferentiableOn ℂ E (ball z (r z)) ∧
      EqOn E H (ball z (r z) \ {y | g y = 0}) := by
    intro z hz
    exact ReciprocityTheory.L2DbarEstimates.C.ext n (ball z (r z)) g H isOpen_ball (hg.mono (hrU z hz))
      (hH.mono (fun y hy => ⟨hrU z hz hy.1, hy.2⟩)) (hint z hz)
  choose! E hEd hEe using hE

  have hagree : ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ ball y (r y) ∩ ball z (r z), E y w = E z w := by
    intro y hy z hz w hw
    have hwU : w ∈ U := hrU y hy hw.1
    have hopen : IsOpen (ball y (r y) ∩ ball z (r z)) := isOpen_ball.inter isOpen_ball
    have hc1 : ContinuousAt (E y) w :=
      (hEd y hy).continuousOn.continuousAt (isOpen_ball.mem_nhds hw.1)
    have hc2 : ContinuousAt (E z) w :=
      (hEd z hz).continuousOn.continuousAt (isOpen_ball.mem_nhds hw.2)
    have hfreq : ∃ᶠ v in 𝓝 w, E y v - E z v ∈ ({0} : Set ℂ) := by
      have h1 := (dense_nonzero hU hUc hg hg0 hwU).and_eventually
        (hopen.mem_nhds hw : ∀ᶠ v in 𝓝 w, v ∈ ball y (r y) ∩ ball z (r z))
      refine h1.mono ?_
      rintro v ⟨⟨-, hgv⟩, hv1, hv2⟩
      rw [Set.mem_singleton_iff, sub_eq_zero, hEe y hy ⟨hv1, hgv⟩, hEe z hz ⟨hv2, hgv⟩]
    have h0 := isClosed_singleton.mem_of_frequently_of_tendsto hfreq (hc1.sub hc2)
    simpa [sub_eq_zero] using h0
  refine ⟨fun w => E w w, ?_, ?_⟩
  · intro z hz
    have hev : (fun w => E w w) =ᶠ[𝓝 z] E z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hr z hz)), hU.mem_nhds hz]
        with w hw hwU
      exact hagree w hwU z hz w ⟨mem_ball_self (hr w hwU), hw⟩
    exact (((hEd z hz).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (hr z hz)))).congr_of_eventuallyEq hev).differentiableWithinAt
  · rintro w ⟨hwU, hgw⟩
    exact hEe w hwU ⟨mem_ball_self (hr w hwU), hgw⟩
end ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC
