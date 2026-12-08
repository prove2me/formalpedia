-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalPrimitiveGeneratorCommute
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:55:33.933439+00:00
-- url     : https://prove2.me/submissions/29dbe9ca-0b3e-44f5-aeb3-877cd1c42f3e

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) [SFinite L.ν]
    (d s : ℝ) (U C ρ : ℝ → ℝ) :
    let μ := volume.restrict (Ioo (0 : ℝ) s)
    let ν := L.ν.restrict (Iio (0 : ℝ))
    let J := SpectrallyNegativeLevy.generatorIntegrand
    let B (p : ℝ × ℝ) := ρ p.1*J U (s-p.1) p.2
    let U₂ (u : ℝ) := (L.σ^2/2)*iteratedDeriv 2 U (s-u)
    let U₁ (u : ℝ) := deriv U (s-u)
    let U₀ (u : ℝ) := U (s-u)
    Integrable (fun u => ρ u*U₂ u) μ →
    Integrable (fun u => ρ u*U₁ u) μ →
    Integrable (fun u => ρ u*U₀ u) μ →
    (L.σ^2/2)*iteratedDeriv 2 C s = (∫ u, ρ u*U₂ u ∂μ) →
    deriv C s = (∫ u, ρ u*U₁ u ∂μ) →
    C s = (∫ u, ρ u*U₀ u ∂μ) →
    Integrable B (μ.prod ν) →
    (∀ᵐ z ∂ν, J C s z = ∫ u, B (u,z) ∂μ) →
    (∀ t > 0, discountedGenerator L d U t = 1) →
    discountedGenerator L d C s = ∫ u in Ioo (0 : ℝ) s, ρ u := by
  dsimp only
  let μ := volume.restrict (Ioo (0 : ℝ) s)
  let ν := L.ν.restrict (Iio (0 : ℝ))
  let J := SpectrallyNegativeLevy.generatorIntegrand
  let B (p : ℝ × ℝ) := ρ p.1*J U (s-p.1) p.2
  let U₂ (u : ℝ) := (L.σ^2/2)*iteratedDeriv 2 U (s-u)
  let U₁ (u : ℝ) := deriv U (s-u)
  let U₀ (u : ℝ) := U (s-u)
  intro h₂ h₁ h₀ e₂ e₁ e₀ hB he hForce
  change Integrable B (μ.prod ν) at hB
  change ∀ᵐ z ∂ν, J C s z = ∫ u, B (u,z) ∂μ at he
  have hJ : (∫ z, J C s z ∂ν) = ∫ u, ∫ z, B (u,z) ∂ν ∂μ := by
    rw [integral_congr_ae he,← integral_prod_symm B hB,integral_prod B hB]
  have hJ1 (u : ℝ) : (∫ z, B (u,z) ∂ν) = ρ u*(∫ z, J U (s-u) z ∂ν) := by
    dsimp [B]
    rw [integral_const_mul]
  have hR : (fun u => ρ u*U₂ u+(L.c*(ρ u*U₁ u))+(∫ z, B (u,z) ∂ν)-d*(ρ u*U₀ u))
      = fun u => ρ u*discountedGenerator L d U (s-u) := by
    funext u
    rw [hJ1]
    dsimp [U₂,U₁,U₀,J,ν,discountedGenerator,SpectrallyNegativeLevy.generator]
    ring
  have hI₂ : Integrable (fun u => ρ u*U₂ u) μ := h₂
  have hI₁ : Integrable (fun u => L.c*(ρ u*U₁ u)) μ := h₁.const_mul _
  have hI₀ : Integrable (fun u => d*(ρ u*U₀ u)) μ := h₀.const_mul _
  have hIB : Integrable (fun u => ∫ z, B (u,z) ∂ν) μ := hB.integral_prod_left
  have eAB : (∫ u, ρ u*U₂ u+L.c*(ρ u*U₁ u) ∂μ) =
      (∫ u, ρ u*U₂ u ∂μ)+(∫ u, L.c*(ρ u*U₁ u) ∂μ) := by
    simpa only [Pi.add_apply] using integral_add hI₂ hI₁
  have eABC : (∫ u, ρ u*U₂ u+L.c*(ρ u*U₁ u)+(∫ z, B (u,z) ∂ν) ∂μ) =
      (∫ u, ρ u*U₂ u+L.c*(ρ u*U₁ u) ∂μ)+(∫ u,∫ z, B (u,z) ∂ν ∂μ) := by
    simpa only [Pi.add_apply] using integral_add (hI₂.add hI₁) hIB
  have eABCD : (∫ u, ρ u*U₂ u+L.c*(ρ u*U₁ u)+(∫ z, B (u,z) ∂ν)-d*(ρ u*U₀ u) ∂μ) =
      (∫ u, ρ u*U₂ u+L.c*(ρ u*U₁ u)+(∫ z, B (u,z) ∂ν) ∂μ)-(∫ u, d*(ρ u*U₀ u) ∂μ) := by
    simpa only [Pi.add_apply,Pi.sub_apply] using integral_sub ((hI₂.add hI₁).add hIB) hI₀
  unfold discountedGenerator SpectrallyNegativeLevy.generator
  change L.σ^2/2*iteratedDeriv 2 C s + L.c*deriv C s + (∫ z, J C s z ∂ν)-d*C s = ∫ u, ρ u ∂μ
  rw [e₂,e₁,e₀,hJ,← integral_const_mul,← integral_const_mul]
  change ((∫ u, ρ u*U₂ u ∂μ)+(∫ u, L.c*(ρ u*U₁ u) ∂μ))+(∫ u,∫ z, B (u,z) ∂ν ∂μ)-
    (∫ u, d*(ρ u*U₀ u) ∂μ) = ∫ u, ρ u ∂μ
  rw [← eAB,← eABC,← eABCD,hR]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b:=s))] with u hu
  rw [hForce _ (sub_pos.mpr hu.2),mul_one]
