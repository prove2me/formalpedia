-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.parisianScaleHarmonicOfPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:10:53.757993+00:00
-- url     : https://prove2.me/submissions/556c33a5-50e2-467f-a155-f8cf537c4da1

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_40.hex_89.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombination
import Theorems.hex_85.hex_33.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionRegularity
import Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_4f.hex_44.Thm_AvramDividend_Classical_levy_exponential_generatorIntegrable_of_moment
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) (hWC : ContDiffOn ℝ 1 W (Ioi 0)) :
    let θ := phi L (p+q)
    let E (y : ℝ) := Real.exp (θ*y)
    let U := Noba2018.Periodic.Wbar W
    let C (x : ℝ) := ∫ u in Ioo (0 : ℝ) x, E u*U (x-u)
    let Z := parisianScale L p q W
    0 ≤ θ → L.ψ θ = p+q →
    (∀ y : ℝ, Z y = E y-p*(U y+θ*C y)) →
    (∀ y > 0, Noba2018.Periodic.discountedGenerator L q U y = 1) →
    (∀ y > 0, Noba2018.Periodic.discountedGenerator L q C y = ∫ u in Ioo (0 : ℝ) y, E u) →
    ∀ x > 0, L.GeneratorIntegrable Z x ∧ L.generator Z x - q*Z x = 0 := by
  dsimp only
  intro hθ hψ hZ hUG hCG x hx
  let θ := phi L (p+q)
  let E (y : ℝ) := Real.exp (θ*y)
  let U := Noba2018.Periodic.Wbar W
  let C (y : ℝ) := ∫ u in Ioo (0 : ℝ) y, E u * U (y-u)
  let B (y : ℝ) := U y+θ*C y
  let F (y : ℝ) := E y + (-p)*B y
  let Z := parisianScale L p q W
  have he (y : ℝ) : HasDerivAt E (θ*E y) y := by
    simpa [E, mul_comm (Real.exp _) θ] using (((hasDerivAt_id y).const_mul θ).exp)
  have he2 : ContDiff ℝ 2 E := (contDiff_const.mul contDiff_id).exp
  have hU0 := (Noba2018.Periodic.Bridges.scalePrimitiveCausal W
    hW.1 hW.2.1 hW.2.2.2.1).2.2.1
  obtain ⟨hU,hD,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives W
    hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  have hU2 : ContDiffOn ℝ 2 U (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
    · exact fun y hy => (hD y (show 0 < y from hy).ne').differentiableAt.differentiableWithinAt
    · exact hWC.congr (fun y hy => (hD y (show 0 < y from hy).ne').deriv)
  have hEI : L.GeneratorIntegrable E x :=
    levy_exponential_generatorIntegrable_of_moment L θ x hθ
      (levyWeight_integrable L).integrableOn
  have hUI : L.GeneratorIntegrable U x :=
    Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness L U hU0
      hU.continuousOn ⟨fun _ => hU2.of_le (by norm_num),fun _ => hU2⟩ x hx
  obtain ⟨hC,hC0,hC1,hC2⟩ := Noba2018.Periodic.Bridges.causalScaleConvolutionRegularity
    W E (fun y => θ*E y) hW.1 hW.2.1 hW.2.2.2.1 hW.2.2.1
    (fun y _ => he y) (continuous_const.mul he2.continuous).continuousOn
  have hCI : L.GeneratorIntegrable C x :=
    Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness L C
      (fun t ht => hC0 t ht.le) hC.continuousOn
      ⟨fun _ => hC2.of_le (by norm_num),fun _ => hC2⟩ x hx
  have hu := hU2.contDiffAt (Ioi_mem_nhds hx)
  have hc := hC2.contDiffAt (Ioi_mem_nhds hx)
  have hdU := (hD x hx.ne').differentiableAt
  have hdC := hc.differentiableAt (by norm_num)
  have hBF := Noba2018.Periodic.Bridges.discountedGeneratorLinearCombination
    L q x 1 θ U C hUI hCI hdU hdC (Or.inr ⟨hu,hc⟩)
  simp only [one_mul] at hBF
  change L.GeneratorIntegrable B x ∧ Noba2018.Periodic.discountedGenerator L q B x =
      Noba2018.Periodic.discountedGenerator L q U x + θ * Noba2018.Periodic.discountedGenerator L q C x at hBF
  have hFF := Noba2018.Periodic.Bridges.discountedGeneratorLinearCombination
    L q x 1 (-p) E B hEI hBF.1 (he x).differentiableAt
    (hdU.add (hdC.const_mul θ)) (Or.inr ⟨he2.contDiffAt,hu.add (contDiffAt_const.mul hc)⟩)
  simp only [one_mul] at hFF
  change L.GeneratorIntegrable F x ∧ Noba2018.Periodic.discountedGenerator L q F x =
      Noba2018.Periodic.discountedGenerator L q E x + (-p) * Noba2018.Periodic.discountedGenerator L q B x at hFF
  have hZ' : Z = F := by
    funext y
    change Z y = F y
    rw [show Z y = E y-p*B y from hZ y]
    simp [F, sub_eq_add_neg]
  have hLG : θ*(∫ u in Ioo (0 : ℝ) x, E u) = E x - 1 := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun y _ => he y) ((continuous_const.mul he2.continuous).intervalIntegrable 0 x)
    have hE0 : E 0 = 1 := by simp [E]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hx.le,
      integral_Ioc_eq_integral_Ioo, hE0] at H
    exact H
  have hEG : Noba2018.Periodic.discountedGenerator L q E x = p*E x := by
    change L.generator (fun y => Real.exp (θ*y)) x - q*E x = _
    rw [generator_exp_eq_psi, show L.ψ θ = p + q from hψ]
    change E x * (p+q) - q*E x = p*E x
    ring
  have hBG : Noba2018.Periodic.discountedGenerator L q B x = E x := by
    rw [hBF.2, show Noba2018.Periodic.discountedGenerator L q U x = 1 from hUG x hx,
      show Noba2018.Periodic.discountedGenerator L q C x =
        ∫ u in Ioo (0 : ℝ) x, E u from hCG x hx, hLG]
    ring
  change L.GeneratorIntegrable Z x ∧ Noba2018.Periodic.discountedGenerator L q Z x = 0
  rw [hZ']
  refine ⟨hFF.1, ?_⟩
  rw [hFF.2,hEG,hBG]
  ring
