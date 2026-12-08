-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.killedSquareControl
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:34:11.923178+00:00
-- url     : https://prove2.me/submissions/c498f133-94b5-4e7e-86ea-6d9bcf3be5c8

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Filter
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (hμ : μ ≤ ν) (X : Ω → ℝ) (s m₀ m₁ m₂ : ℝ)
    (h₀ : Integrable (fun _ : Ω => (1:ℝ)) ν)
    (h₁ : Integrable (fun w => Real.exp (s*X w)) ν)
    (h₂ : Integrable (fun w => Real.exp (2*s*X w)) ν)
    (hM₀ : (∫ _ : Ω, (1:ℝ) ∂ν) = m₀)
    (hM₁ : (∫ w, Real.exp (s*X w) ∂ν) = m₁)
    (hM₂ : (∫ w, Real.exp (2*s*X w) ∂ν) = m₂) :
    Integrable (fun w => (Real.exp (s*X w)-1)^2) μ ∧
      (∫ w, (Real.exp (s*X w)-1)^2 ∂μ) ≤ m₂-2*m₁+m₀ := by
  let F (w : Ω) := Real.exp (s*X w)
  let G (w : Ω) := Real.exp (2*s*X w)
  let H (w : Ω) := (F w-1)^2
  have he (w : Ω) : H w = G w-2*F w+1 := by
    calc
      _ = F w*F w-2*F w+1 := by dsimp [H]; ring
      _ = _ := by
        dsimp only [F,G]
        rw [← Real.exp_add, show s*X w+s*X w = 2*s*X w by ring]
  have hI₁ : Integrable (fun w => 2*F w) ν := h₁.const_mul 2
  have hI₂ : Integrable G ν := h₂
  have hT : Integrable (fun w => G w-2*F w+1) ν := (hI₂.sub hI₁).add h₀
  have hInt : Integrable H ν := hT.congr (ae_of_all _ (fun w => (he w).symm))
  refine ⟨hInt.mono_measure hμ, ?_⟩
  have hI : (∫ w, H w ∂μ) ≤ ∫ w, H w ∂ν :=
    integral_mono_measure hμ (ae_of_all _ (fun w => sq_nonneg (F w-1))) hInt
  refine hI.trans_eq ?_
  simp_rw [he]
  have H₁ : (∫ w, (G w-2*F w+1) ∂ν) =
      (∫ w, (G w-2*F w) ∂ν)+(∫ _ : Ω, (1:ℝ) ∂ν) := by
    exact integral_add (hI₂.sub hI₁) h₀
  have H₂ : (∫ w, (G w-2*F w) ∂ν) =
      (∫ w, G w ∂ν)-(∫ w, 2*F w ∂ν) := integral_sub hI₂ hI₁
  rw [H₁,H₂,integral_const_mul,hM₀]
  change ((∫ w, Real.exp (2*s*X w) ∂ν) - 2*(∫ w, Real.exp (s*X w) ∂ν) + m₀) = _
  rw [hM₂,hM₁]
