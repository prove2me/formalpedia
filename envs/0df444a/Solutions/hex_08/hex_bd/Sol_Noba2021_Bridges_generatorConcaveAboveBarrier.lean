-- Prove2me | solution 1 for Noba2021.Bridges.generatorConcaveAboveBarrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:42:11.699932+00:00
-- url     : https://prove2.me/submissions/4d7d7aa7-758a-46ce-b8b6-031a467b34b4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (w d e : ℝ → ℝ)
    (a q : ℝ)
    (hc : ConcaveOn ℝ univ w)
    (hAff : ∀ x ≥ a, w x = w a+x-a)
    (hD : ∀ x ≥ a, d x = 1 ∧ e x = 0)
    (hI : ∀ x ≥ a, Integrable (jumpIntegrand w d x) M.ν) :
    ConcaveOn ℝ (Ici a) (fun x => generator M w d e x-q*w x) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u v hu hv huv
  let z := u*x+v*y
  have hz : a ≤ z := by
    change a ≤ u*x+v*y
    have H := add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    rwa [← add_mul,huv,one_mul] at H
  have hAff' : w z = u*w x+v*w y := by
    rw [hAff _ hz,hAff _ hx,hAff _ hy]
    dsimp [z]
    linear_combination (a-w a)*huv
  have hJ (j : ℝ) : u*jumpIntegrand w d x j+v*jumpIntegrand w d y j ≤ jumpIntegrand w d z j := by
    have H := hc.2 (mem_univ (x+j)) (mem_univ (y+j)) hu hv huv
    have he : u*(x+j)+v*(y+j)=z+j := by dsimp [z]; linear_combination j*huv
    change u*w (x+j)+v*w (y+j) ≤ w (u*(x+j)+v*(y+j)) at H
    rw [he] at H
    unfold jumpIntegrand
    rw [(hD x hx).1,(hD y hy).1,(hD z hz).1,hAff']
    by_cases hj : |j| < 1
    · simp only [if_pos hj,one_mul]
      linear_combination H - j*huv
    · simp only [if_neg hj]
      linarith
  have H := integral_mono ((hI x hx).const_mul u |>.add ((hI y hy).const_mul v)) (hI z hz) hJ
  change (∫ j, u*jumpIntegrand w d x j+v*jumpIntegrand w d y j ∂M.ν) ≤
    ∫ j, jumpIntegrand w d z j ∂M.ν at H
  rw [integral_add ((hI x hx).const_mul u) ((hI y hy).const_mul v),integral_const_mul,integral_const_mul] at H
  change u*(generator M w d e x-q*w x)+v*(generator M w d e y-q*w y) ≤
    generator M w d e z-q*w z
  unfold generator
  rw [(hD x hx).1,(hD x hx).2,(hD y hy).1,(hD y hy).2,(hD z hz).1,(hD z hz).2,hAff']
  simp only [mul_zero,mul_one,add_zero]
  linear_combination H + M.γ*huv
