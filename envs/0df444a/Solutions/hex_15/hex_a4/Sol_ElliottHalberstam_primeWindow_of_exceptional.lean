-- Prove2me | solution 1 for ElliottHalberstam.primeWindow_of_exceptional
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:26:26.518052+00:00
-- url     : https://prove2.me/submissions/fab371af-bbb3-401b-9db4-4d739329f154

import Mathlib
import Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli
import Theorems.hex_51.hex_23.Thm_ElliottHalberstam_ordinaryModuli_saving

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ θ : ℝ} (hθ : θ ≤ 1)
    (h : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ exceptionalModuli σ θ A x, E x q ≤ C * x / Real.log x ^ A) :
    PrimeWindowBound σ θ := by
  intro A hA
  obtain ⟨C, hC, hc⟩ := h A hA
  refine ⟨8 + C, by positivity, fun x hx ↦ ?_⟩
  have hs : exceptionalModuli σ θ A x ⊆ primeWindow σ θ x := filter_subset _ _
  rw [← sum_sdiff hs, add_mul, add_div]
  exact add_le_add (ordinaryModuli_saving hθ hx) (hc x hx)
