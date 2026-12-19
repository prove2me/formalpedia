-- Prove2me | solution 1 for ChoresWMMS.packing_promise_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:58:37.715341+00:00
-- url     : https://prove2.me/submissions/5cd777ed-0db2-412d-a18e-c116bbcf66e4

import Theorems.hex_e1.hex_a8.Thm_ChoresWMMS_multiscale_fractional_bound
import Theorems.hex_75.hex_0e.Thm_ChoresWMMS_additive_assignment_rounding

open Finset

theorem solution {m n : ℕ} [NeZero m] (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (c : Fin m → Fin n → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : Fin n → Fin m, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) :
    ∃ σ : Fin n → Fin m, ∀ i, ∑ h ∈ univ.filter (fun h => σ h = i), c i h ≤
      (ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) * w i := by
  obtain ⟨x, hx0, hxel, hx1, hxload⟩ :=
    ChoresWMMS.multiscale_fractional_bound w hw c hc hpack ρ r hρ hρr
  set β := (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)
  have hb : ∀ i h, 0 < x i h → c i h ≤ ρ * w i := by
    intro i h hpos
    by_contra hlt
    push Not at hlt
    have := hxel i h hlt
    linarith
  obtain ⟨σ, -, hσ⟩ := ChoresWMMS.additive_assignment_rounding c (fun i => β * w i)
    (fun i => ρ * w i) hc x hx0 hx1 hxload
    (fun i => mul_nonneg (by linarith) (hw i).le) hb
  refine ⟨σ, fun i => ?_⟩
  have := hσ i
  linarith
