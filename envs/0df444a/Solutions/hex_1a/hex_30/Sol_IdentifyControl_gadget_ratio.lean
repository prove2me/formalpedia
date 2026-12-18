-- Prove2me | solution 1 for IdentifyControl.gadget_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:09:00.196668+00:00
-- url     : https://prove2.me/submissions/aa3adb52-e0f3-4eaa-8b9a-42e5fbdd295e

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX
import Theorems.hex_d6.hex_95.Thm_IdentifyControl_gadget_approx
import Theorems.hex_21.hex_de.Thm_IdentifyControl_card_Xsc
import Theorems.hex_39.hex_d3.Thm_IdentifyControl_final_estimate

set_option autoImplicit false

open IdentifyControl SCX

theorem solution {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (hn : 128 ≤ n) (S : Finset (Arc n r)) (hS : IsIdentifying (Xsc fam) S)
    (happrox : ∀ S' : Finset (Arc n r), IsIdentifying (Xsc fam) S' →
      (S.card : ℝ) ≤ 1 / 4 * Real.log (Xsc fam).ncard * S'.card)
    (C₀ : Finset (Fin r)) (hC₀ : ∀ u : Fin n, ∃ T ∈ C₀, u ∈ fam T) (hm : 6 ≤ C₀.card) :
    ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧
      (C.card : ℝ) < 18 / 25 * Real.log n * C₀.card := by
  obtain ⟨C, hC, hcard⟩ := gadget_approx fam hcov _ S hS happrox C₀ hC₀
  refine ⟨C, hC, lt_of_le_of_lt hcard ?_⟩
  have e : ((Xsc fam).ncard : ℝ) = (ll n : ℝ) * (n + 1) := by
    rw [card_Xsc fam hcov]; push_cast; ring
  rw [e]
  exact final_estimate n C₀.card hn hm
