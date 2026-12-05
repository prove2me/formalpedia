-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.causalConvolutionEquation_localGainV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:42:19.565777+00:00
-- url     : https://prove2.me/submissions/4213a792-9ac1-4a77-b297-a6f03d0cce35

import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Theorems.hex_e5.hex_2c.Thm_Kyprianou_Ch08_StageB_positiveSupportCutoff_contDiffV1
import Theorems.hex_82.hex_3c.Thm_Kyprianou_Ch08_StageB_contDiff_compactSupport_iteratedDeriv_boundV1
import Theorems.hex_66.hex_e8.Thm_Kyprianou_Ch08_StageB_positiveRegularityCutoffs_existsV1
import Theorems.hex_32.hex_b3.Thm_Kyprianou_Ch08_StageB_causalSmoothCutoff_weightedDeriv_integrableV1
import Theorems.hex_69.hex_9b.Thm_Kyprianou_Ch08_StageB_causalWeightedBV_continuousAt_zeroV1
import Theorems.hex_c5.hex_4d.Thm_Kyprianou_Ch08_StageB_shiftCommutator_gainsDerivativeV1
import Theorems.hex_c9.hex_5b.Thm_Kyprianou_Ch08_StageB_integrable_mul_of_measurableNormBoundV1
import Theorems.hex_99.hex_51.Thm_Kyprianou_Ch08_StageB_causalLocalizedIntegralEquationV1
import Theorems.hex_fc.hex_02.Thm_Kyprianou_Ch08_StageB_cutoffShiftCommutator_compactSupportV1
import Theorems.hex_bb.hex_00.Thm_Kyprianou_Ch08_StageB_contDiff_boundedTranslateIntegral_fixedPointV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

private theorem weightedDerivativeIntegrableOnV1 (H : ℝ → ℝ) (A : ℝ) (_hA : 0 < A)
    (hBV : BoundedVariationOn (fun x : ℝ => x * H x) univ)
    (hH : Integrable H volume)
    (hdiff : DifferentiableOn ℝ H (Ioi (0 : ℝ))) :
    IntegrableOn (fun t : ℝ => t * deriv H t) (Ioo (0 : ℝ) A) volume := by
  let F := fun t : ℝ => t * H t
  have hVar : BoundedVariationOn F (uIcc (0 : ℝ) A) := hBV.mono (subset_univ _)
  have hInt : IntervalIntegrable (deriv F) volume 0 A := hVar.intervalIntegrable_deriv
  have hp : IntegrableOn (deriv F) (Ioo (0 : ℝ) A) volume :=
    hInt.1.mono_set Ioo_subset_Ioc_self
  have hprod (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) A) : deriv F t = H t + t * deriv H t := by
    have hd := (hdiff t ht.1).differentiableAt (Ioi_mem_nhds ht.1)
    have hh := ((hasDerivAt_id t).mul hd.hasDerivAt).deriv
    have heq : id * H = F := rfl
    simpa only [heq, id_eq, one_mul] using hh
  have hInt2 : IntegrableOn (fun t : ℝ => deriv F t - H t) (Ioo (0 : ℝ) A) volume :=
    hp.sub hH.integrableOn
  exact hInt2.congr_fun (fun t ht => by
    change deriv F t - H t = t * deriv H t
    rw [hprod t ht]
    ring) measurableSet_Ioo

theorem solution
    (H f u : ℝ → ℝ) (n : ℕ)
    (hHm : Measurable H) (hH : Integrable H volume) (hu : Integrable u volume)
    (hHz : ∀ t ≤ 0, H t = 0) (huz : ∀ t ≤ 0, u t = 0)
    (hHmass : (∫ t : ℝ, ‖H t‖) < 1)
    (hHreg : ContDiffOn ℝ ((n : ℕ∞ω) + 1) H (Ioi (0 : ℝ)))
    (hFreg : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f (Ioi (0 : ℝ)))
    (hUreg : ContDiffOn ℝ n u (Ioi (0 : ℝ)))
    (hBV : BoundedVariationOn (fun t : ℝ => t * H t) univ)
    (hEq : u = f + boundedTranslateIntegralV1 H u) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) u (Ioi (0 : ℝ)) := by
  apply (isOpen_Ioi.contDiffOn_iff).2
  intro x₀ hx₀'
  have hx₀ : 0 < x₀ := hx₀'
  obtain ⟨D⟩ := positiveRegularityCutoffs_existsV1 x₀ hx₀
  let m := n+1
  let S := D.β * H
  let Far := D.η * S
  let U := D.η * u
  let V := D.χ * u
  let Tail := u-U
  let G := D.χ*f + shiftCommutatorV1 S D.χ U + D.χ*boundedTranslateIntegralV1 Far Tail
  have hm : (m : ℕ∞ω) = (n : ℕ∞ω) + 1 := Nat.cast_add n 1
  have hfinite (j : ℕ) : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
    rw [← WithTop.coe_natCast]
    exact WithTop.coe_le_coe.mpr le_top
  have hsucc : (n : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := hm ▸ hfinite m
  have hηz (x : ℝ) (hx : x < x₀/8) : D.η x = 0 := by
    by_contra hh
    exact (not_lt_of_ge (D.ηsupport x hh).le) hx
  have hχz (x : ℝ) (hx : x < x₀/2) : D.χ x = 0 := by
    by_contra hh
    exact (not_lt_of_ge (D.χsupport x hh).1.le) hx
  have hLoc : ContDiff ℝ n U := positiveSupportCutoff_contDiffV1 D.η u n (x₀/8)
    (by positivity) (D.ηsmooth.of_le (hfinite _)) hηz hUreg
  have hV : ContDiff ℝ n V := positiveSupportCutoff_contDiffV1 D.χ u n (x₀/2)
    (by positivity) (D.χsmooth.of_le (hfinite _)) hχz hUreg
  have hχf : ContDiff ℝ m (D.χ*f) := positiveSupportCutoff_contDiffV1 D.χ f m
    (x₀/2) (by positivity) (D.χsmooth.of_le (hfinite _)) hχz (hm ▸ hFreg)
  have hSreg : ContDiffOn ℝ m S (Ioi (0 : ℝ)) :=
    (D.βsmooth.of_le (hfinite _)).contDiffOn.mul (hm ▸ hHreg)
  have hFar : ContDiff ℝ m Far := positiveSupportCutoff_contDiffV1 D.η S m
    (x₀/8) (by positivity) (D.ηsmooth.of_le (hfinite _)) hηz hSreg
  have hSm : Measurable S := D.βsmooth.continuous.measurable.mul hHm
  have hS : Integrable S volume := by
    rw [show S = H*D.β from mul_comm _ _]
    apply integrable_mul_of_measurableNormBoundV1 hH D.βsmooth.continuous.measurable 1
    intro t
    simpa [Real.norm_of_nonneg (D.βrange t).1] using (D.βrange t).2
  have hSrate : (∫ t : ℝ, ‖S t‖) < 1 := by
    apply lt_of_le_of_lt _ hHmass
    refine integral_mono hS.norm hH.norm fun t => ?_
    change ‖D.β t * H t‖ ≤ ‖H t‖
    rw [norm_mul, Real.norm_of_nonneg (D.βrange t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.βrange t).2
  have hSz (t : ℝ) (ht : t ≤ 0) : S t = 0 := by
    simp [S, Pi.mul_apply, hHz t ht]
  have hHd : DifferentiableOn ℝ H (Ioi (0 : ℝ)) :=
    hHreg.differentiableOn (by simp)
  have hSd : DifferentiableOn ℝ S (Ioi (0 : ℝ)) :=
    hSreg.differentiableOn (by
      rw [hm]
      simp)
  have hW : ContinuousAt (fun t : ℝ => t*S t) 0 := by
    have hw := causalWeightedBV_continuousAt_zeroV1 H hH hHz hBV
    have hE : (fun t : ℝ => t*S t) = fun t => D.β t * (t*H t) := by
      funext t
      change t * (D.β t * H t) = _
      ring
    rw [hE]
    exact D.βsmooth.continuous.continuousAt.mul hw
  obtain ⟨Cβ,_,hCβ⟩ := contDiff_compactSupport_iteratedDeriv_boundV1 D.β 1
    (D.βsmooth.of_le (hfinite _)) D.βcompact
  have hWI : Integrable (fun t : ℝ => t * deriv S t) volume :=
    causalSmoothCutoff_weightedDeriv_integrableV1 H D.β (3*x₀) Cβ (by positivity)
      hH hHz hHd
      (weightedDerivativeIntegrableOnV1 H (3*x₀) (by positivity) hBV hH hHd)
      (D.βsmooth.of_le (hfinite _)) D.βsupport
      (fun t => by simpa only [iteratedDeriv_zero] using hCβ 0 (by simp) t)
      (fun t => by simpa only [iteratedDeriv_one] using hCβ 1 (by simp) t)
  have hUS : HasCompactSupport U := D.ηcompact.mul_right
  have hVS : HasCompactSupport V := D.χcompact.mul_right
  have hFS : HasCompactSupport Far := D.ηcompact.mul_right
  obtain ⟨CU,hCU0,hCU⟩ := contDiff_compactSupport_iteratedDeriv_boundV1 U n hLoc hUS
  obtain ⟨CV,_,hCV⟩ := contDiff_compactSupport_iteratedDeriv_boundV1 V n hV hVS
  obtain ⟨CF,_,hCF⟩ := contDiff_compactSupport_iteratedDeriv_boundV1 Far m hFar hFS
  obtain ⟨Cχ,hCχ0,hCχ⟩ := contDiff_compactSupport_iteratedDeriv_boundV1 D.χ m
    (D.χsmooth.of_le (hfinite _)) D.χcompact
  have hComm : ContDiff ℝ m (shiftCommutatorV1 S D.χ U) := by
    rw [hm]
    apply shiftCommutator_gainsDerivativeV1 S hS hSm hSz hSd hW hWI n D.χ U (max Cχ CU)
      (hCχ0.trans (le_max_left _ _)) (D.χsmooth.of_le hsucc) hLoc
    · exact fun j hj x => (hCχ j hj x).trans (le_max_left _ _)
    · exact fun j hj x => (hCU j hj x).trans (le_max_right _ _)
  have hTail : Integrable Tail volume := by
    have hU : Integrable U volume := by
      rw [show U = u*D.η from mul_comm _ _]
      apply integrable_mul_of_measurableNormBoundV1 hu D.ηsmooth.continuous.measurable 1
      intro t
      simpa [Real.norm_of_nonneg (D.ηrange t).1] using (D.ηrange t).2
    exact hu.sub hU
  have hFarConv : ContDiff ℝ m (boundedTranslateIntegralV1 Far Tail) := by
    exact hFS.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hFar hTail.locallyIntegrable
  have hG : ContDiff ℝ m G :=
    (hχf.add hComm).add ((D.χsmooth.of_le (hfinite _)).mul hFarConv)
  have hGS : HasCompactSupport G :=
    (D.χcompact.mul_right.add (cutoffShiftCommutator_compactSupportV1 x₀ hx₀ D H U hHz)).add
      D.χcompact.mul_right
  obtain ⟨CG,_,hCG⟩ := contDiff_compactSupport_iteratedDeriv_boundV1 G m hG hGS
  have hFix : V = G + boundedTranslateIntegralV1 S V := by
    exact causalLocalizedIntegralEquationV1 x₀ hx₀ D H u f hH hu hHz huz
      ⟨Cχ, fun t => by simpa only [iteratedDeriv_zero] using hCχ 0 (by simp) t⟩
      hLoc.continuous ⟨CU, fun t => by simpa only [iteratedDeriv_zero] using hCU 0 (by simp) t⟩
      hFar.continuous ⟨CF, fun t => by simpa only [iteratedDeriv_zero] using hCF 0 (by simp) t⟩
      hV.continuous ⟨CV, fun t => by simpa only [iteratedDeriv_zero] using hCV 0 (by simp) t⟩ hEq
  have h := contDiff_boundedTranslateIntegral_fixedPointV1 S G V m CV (fun _ => CG)
    hS hSm hSrate hV.continuous (fun t => by simpa only [iteratedDeriv_zero] using hCV 0 (by simp) t)
    hG hCG hFix
  have hh : u =ᶠ[𝓝 x₀] V := by
    filter_upwards [D.χone] with t ht
    change D.χ t = 1 at ht
    simp [V, Pi.mul_apply, ht]
  rw [← hm]
  exact h.contDiffAt.congr_of_eventuallyEq hh

