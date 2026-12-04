-- Prove2me | solution 1 for rogozinGammaTailLaplaceDeterminesBetaPrimeCDFV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:28:00.454604+00:00
-- url     : https://prove2.me/submissions/9897b6d9-f434-436d-8b6e-968aa0ff6484

import Theorems.hex_3f.hex_ed.Thm_rogozinBetaPrimeDiscountedLaplaceV1
import Theorems.hex_ac.hex_0d.Thm_rogozinBetaPrimeDensityCumulativeV1
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (p a : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hFinite : ∀ b : ℝ, 0 < b →
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-b*y)) ∂ν) < ⊤)
    (hTransform : ∀ b : ℝ, 0 < b →
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-b*y)) ∂ν) =
      ENNReal.ofReal (b^p / Real.Gamma p) *
      (∫⁻ y in Ioi a, ENNReal.ofReal (y^(p-1)*Real.exp (-b*y)))) :
    ∀ y : ℝ, 0 ≤ y → ν (Iic (a+y)) = ENNReal.ofReal (rogozinPhi p (y/a)) := by
  let C (t : ℝ) := Real.sin (Real.pi*p)/Real.pi * a^p * t^(-p) / (a+t)
  let dens : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (C t))
  let μ : Measure ℝ := dens.map (fun t => a+t)
  have hC : Measurable C := by unfold C; fun_prop
  have hT : Measurable (fun t : ℝ => a+t) := by fun_prop
  have hLap (b : ℝ) (hb : 0 < b) :
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-b*y)) ∂μ) =
        ENNReal.ofReal (b^p/Real.Gamma p) *
          (∫⁻ y in Ioi a, ENNReal.ofReal (y^(p-1)*Real.exp (-b*y))) := by
    unfold μ
    rw [lintegral_map (by fun_prop) hT]
    unfold dens
    rw [lintegral_withDensity_eq_lintegral_mul _ hC.ennreal_ofReal (by fun_prop)]
    simp_rw [Pi.mul_apply, ← ENNReal.ofReal_mul' (Real.exp_nonneg _)]
    exact rogozinBetaPrimeDiscountedLaplaceV1 p a b hp hp1 ha hb
  have he : ν = μ := by
    apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace ν μ hFinite
    intro b hb
    rw [hTransform b hb,hLap b hb]
  intro y hy
  rw [he]
  unfold μ dens
  rw [Measure.map_apply hT measurableSet_Iic]
  have hpre : (fun t : ℝ => a+t) ⁻¹' Iic (a+y) = Iic y := by ext t; simp
  rw [hpre, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic y ∩ Ioi (0:ℝ) = Ioc 0 y by ext t; simp [and_comm]]
  exact rogozinBetaPrimeDensityCumulativeV1 p a y hp hp1 ha hy
