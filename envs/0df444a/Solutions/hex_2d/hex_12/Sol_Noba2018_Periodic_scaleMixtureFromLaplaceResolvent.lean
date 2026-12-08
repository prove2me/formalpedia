-- Prove2me | solution 1 for Noba2018.Periodic.scaleMixtureFromLaplaceResolvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:35:42.602294+00:00
-- url     : https://prove2.me/submissions/a5664de8-c06f-41eb-a243-81fed8fbffc7

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Theorems.hex_01.hex_e4.Thm_Noba2018_Periodic_laplaceMixtureResolvent
import Theorems.hex_e1.hex_fe.Thm_Noba2018_Periodic_laplaceMixtureAnalytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The Stieltjes representation of the resolvent determines the actual scale
pointwise. Add the same exponential majorant to both sides to apply the already
proved nonnegative Laplace uniqueness theorem to the signed mixture. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hα : 0 < phi L q) (hδ : 0 < deriv L.ψ (phi L q))
    (hdom : ∀ s > phi L q, q < L.ψ s)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Iic 0) = 0)
    (hS : ∀ s > phi L q,
      (L.ψ s-q)⁻¹ = (deriv L.ψ (phi L q))⁻¹/(s-phi L q) - ∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) :
    ScaleMixture L q W μ := by
  let α := phi L q
  let A := (deriv L.ψ α)⁻¹
  let ν := μ.restrict (Ioi (0 : ℝ))
  let C := ν.real univ
  let E (x : ℝ) := Real.exp (α*x)
  let M (x : ℝ) := ∫ t, Real.exp (-x*t) ∂ν
  let F (x : ℝ) := W x+C*E x
  let H (x : ℝ) := (A+C)*E x-M x
  have hν : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hAc : 0 ≤ A := (inv_pos.mpr hδ).le
  have hE : Continuous E := by unfold E; fun_prop
  have hCc : ContinuousOn (fun x : ℝ => C*E x) (Ioi 0) := (hE.const_mul C).continuousOn
  have hFc : ContinuousOn F (Ioi 0) := (hW.2.2.1.mono Ioi_subset_Ici_self).add hCc
  have hHc : ContinuousOn H (Ioi 0) := by
    apply (laplaceMixtureAnalytic μ (A+C) α H (fun x _ => rfl)).continuousOn
  have hMle (x : ℝ) (hx : 0 < x) : M x ≤ C := by
    have hb : ∀ᵐ t ∂ν, ‖Real.exp (-x*t)‖ ≤ 1 := hν.mono fun t ht => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) ht.le)
    have he : Integrable (fun t => Real.exp (-x*t)) ν :=
      (integrable_const 1 (μ := ν)).mono' (by
        have he : Continuous (fun t : ℝ => Real.exp (-x*t)) := by fun_prop
        exact he.aestronglyMeasurable) hb
    have hm := integral_mono_ae he (integrable_const (1:ℝ))
      (hν.mono fun t ht => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) ht.le))
    simpa [M,C] using hm
  have hFn (x : ℝ) (hx : 0 < x) : 0 ≤ F x :=
    add_nonneg (hW.2.1 x hx.le) (mul_nonneg hC (Real.exp_pos _).le)
  have hHn (x : ℝ) (hx : 0 < x) : 0 ≤ H x := by
    have he : 1 ≤ E x := Real.one_le_exp (mul_nonneg hα.le hx.le)
    unfold H
    exact sub_nonneg.mpr (hMle x hx |>.trans ((le_add_of_nonneg_left hAc).trans
      (le_mul_of_one_le_right (add_nonneg hAc hC) he)))
  have hLap (s : ℝ) (hs : α < s) :
      let e (x : ℝ) := Real.exp (-s*x)
      IntegrableOn (fun x => e x*F x) (Ioi 0) ∧ IntegrableOn (fun x => e x*H x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), e x*F x) = ∫ x in Ioi (0 : ℝ), e x*H x := by
    let e (x : ℝ) := Real.exp (-s*x)
    have hs0 : 0 < s := hα.trans hs
    have hEE (x : ℝ) : e x*E x = Real.exp (-(s-α)*x) := by
      unfold e E
      rw [← Real.exp_add]
      congr 1
      ring
    have hEint : IntegrableOn (fun x => e x*E x) (Ioi 0) := by
      simpa only [hEE] using exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hs)
    have hEval : (∫ x in Ioi (0 : ℝ), e x*E x) = (s-α)⁻¹ := by
      simp only [hEE]
      simpa only [mul_zero,Real.exp_zero,neg_div,div_neg,neg_neg,one_div] using
        integral_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr hs)) (0:ℝ)
    have hWI : IntegrableOn (fun x => e x*W x) (Ioi 0) ∧
        (∫ x in Ioi (0 : ℝ), e x*W x) = (L.ψ s-q)⁻¹ := by
      simpa only [e,neg_mul] using hW.2.2.2.2 s hs0.le (hdom s hs)
    obtain ⟨hMI,hMV⟩ := laplaceMixtureResolvent ν hν s hs0
    have hMperm (x : ℝ) : (∫ t, Real.exp (-t*x) ∂ν) = M x := by
      unfold M
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change Real.exp (-t*x) = Real.exp (-x*t)
        congr 1
        ring
    have hMI' : IntegrableOn (fun x => e x*M x) (Ioi 0) := by
      simpa only [e, hMperm] using hMI
    have hMV' : (∫ x in Ioi (0 : ℝ), e x*M x) = ∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ := by
      simpa only [e, hMperm] using hMV
    have hEF (x : ℝ) : e x*F x = e x*W x+C*(e x*E x) := by unfold F; ring
    have hEH (x : ℝ) : e x*H x = (A+C)*(e x*E x)-e x*M x := by unfold H; ring
    change IntegrableOn (fun x => e x*F x) (Ioi 0) ∧ IntegrableOn (fun x => e x*H x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), e x*F x) = ∫ x in Ioi (0 : ℝ), e x*H x
    simp_rw [hEF,hEH]
    refine ⟨hWI.1.add (hEint.const_mul _),(hEint.const_mul _).sub hMI',?_⟩
    rw [integral_add hWI.1 (hEint.const_mul _), integral_sub (hEint.const_mul _) hMI',
      integral_const_mul, integral_const_mul, hWI.2,hMV',hEval,hS s hs]
    change A/(s-α) - _ + C*(s-α)⁻¹ = _
    rw [div_eq_mul_inv]
    ring
  refine ⟨inferInstance,hμ,?_⟩
  intro x hx
  have hEq := continuousOn_Ioi_eq_of_laplace_eq F H α hFc hHc hFn hHn hLap x hx
  change W x+C*E x = (A+C)*E x-M x at hEq
  have hR : W x = A*E x-M x := by linarith
  change W x = E x/deriv L.ψ α-M x
  rw [hR]
  unfold A
  ring

