-- Prove2me | solution 1 for Noba2021.Bridges.averagedGeneratorCommutation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:15:02.745249+00:00
-- url     : https://prove2.me/submissions/5600f937-18bc-4f0b-88b9-6f98712c3827

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) [SFinite M.ν]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (q x : ℝ) (w d e : ℝ → ℝ)
    (hW : ∀ y, Integrable (fun s => w (y+s)) μ)
    (hD : Integrable (fun s => d (x+s)) μ) (hE : Integrable (fun s => e (x+s)) μ)
    (hJ : Integrable (fun p : ℝ × ℝ => jumpIntegrand w d (x+p.1) p.2) (μ.prod M.ν)) :
    let A (y : ℝ) := ∫ s, w (y+s) ∂μ
    let B (y : ℝ) := ∫ s, d (y+s) ∂μ
    let C (y : ℝ) := ∫ s, e (y+s) ∂μ
    Integrable (jumpIntegrand A B x) M.ν ∧
      generator M A B C x-q*A x =
        ∫ s, generator M w d e (x+s)-q*w (x+s) ∂μ := by
  dsimp only
  let A (y : ℝ) := ∫ s, w (y+s) ∂μ
  let B (y : ℝ) := ∫ s, d (y+s) ∂μ
  let C (y : ℝ) := ∫ s, e (y+s) ∂μ
  let J (s z : ℝ) := jumpIntegrand w d (x+s) z
  have he (z : ℝ) : jumpIntegrand A B x z = ∫ s, J s z ∂μ := by
    let c : ℝ := if |z| < 1 then z else 0
    have H (s : ℝ) : J s z = w ((x+z)+s)-w (x+s)-c*d (x+s) := by
      unfold J jumpIntegrand c
      rw [show (x+s)+z=(x+z)+s by ring]
      split_ifs <;> ring
    simp_rw [H]
    have hi : Integrable (fun s => w ((x+z)+s)-w (x+s)) μ := (hW (x+z)).sub (hW x)
    rw [integral_sub hi (hD.const_mul c),integral_sub (hW (x+z)) (hW x),integral_const_mul]
    unfold jumpIntegrand A B c
    split_ifs <;> ring
  have hi : Integrable (jumpIntegrand A B x) M.ν := (funext he).symm ▸ hJ.integral_prod_right
  have hI : (∫ z, jumpIntegrand A B x z ∂M.ν) = ∫ s, ∫ z, J s z ∂M.ν ∂μ := by
    simp_rw [he]
    exact (integral_integral_swap hJ).symm
  have h1 : Integrable (fun s => M.γ*d (x+s)) μ := hD.const_mul _
  have h2 : Integrable (fun s => (M.σ2:ℝ)/2*e (x+s)) μ := hE.const_mul _
  have h3 : Integrable (fun s => ∫ z, J s z ∂M.ν) μ := hJ.integral_prod_left
  have h4 : Integrable (fun s => q*w (x+s)) μ := (hW x).const_mul _
  have h12 : Integrable (fun s => M.γ*d (x+s)+(M.σ2:ℝ)/2*e (x+s)) μ := h1.add h2
  have h123 : Integrable (fun s => M.γ*d (x+s)+(M.σ2:ℝ)/2*e (x+s)+(∫ z, J s z ∂M.ν)) μ :=
    h12.add h3
  refine ⟨hi,?_⟩
  change M.γ*B x+(M.σ2:ℝ)/2*C x+(∫ z, jumpIntegrand A B x z ∂M.ν)-q*A x =
    ∫ s, M.γ*d (x+s)+(M.σ2:ℝ)/2*e (x+s)+(∫ z, J s z ∂M.ν)-q*w (x+s) ∂μ
  rw [hI,integral_sub h123 h4,integral_add h12 h3,integral_add h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul]
