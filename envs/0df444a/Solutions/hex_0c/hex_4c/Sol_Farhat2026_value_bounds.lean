-- Prove2me | solution 1 for Farhat2026.value_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:27:03.515688+00:00
-- url     : https://prove2.me/submissions/7579b05d-f98c-409c-8917-181710f42280

import Mathlib
import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace Farhat2026

theorem value_bounds_arch (ε η F s : ℚ) (ℓ : ℤ) (_hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1 / 66)
    (hη2 : η < ε / 11) (hF : 0 < F) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 16) (hs : |s| ≤ F) :
    0 < 1 / 3 + η * (ℓ - 19 / 3 + s / (4 * F)) ∧ 1 / 3 + η * (ℓ - 19 / 3 + s / (4 * F)) < 1 / 2 ∧
      |1 / 3 + η * (ℓ - 19 / 3 + s / (4 * F)) - 1 / 3| < ε := by
  have hℓ0' : (0 : ℚ) ≤ ℓ := by exact_mod_cast hℓ0
  have hℓ1' : (ℓ : ℚ) ≤ 16 := by exact_mod_cast hℓ1
  have hsF : |s / (4 * F)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℚ) < 4 * F), div_le_iff₀ (by linarith)]
    linarith
  rw [abs_le] at hsF
  set P := (ℓ : ℚ) - 19 / 3 + s / (4 * F)
  have hP1 : -(79 / 12) ≤ P := by simp only [P]; linarith [hsF.1]
  have hP2 : P ≤ 119 / 12 := by simp only [P]; linarith [hsF.2]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]
  have : |P| < 10 := by rw [abs_lt]; constructor <;> linarith
  calc η * |P| ≤ η * 10 := by nlinarith [abs_nonneg P]
    _ < ε := by linarith

end Farhat2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Farhat2026 in
theorem solution (ε η F s : ℚ) (ℓ : ℤ) (_hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1 / 66)
    (hη2 : η < ε / 11) (hF : 0 < F) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 16) (hs : |s| ≤ F) :
    0 < 1 / 3 + η * (ℓ - 19 / 3 + s / (4 * F)) ∧ 1 / 3 + η * (ℓ - 19 / 3 + s / (4 * F)) < 1 / 2 ∧
      |1 / 3 + η * (ℓ - 19 / 3 + s / (4 * F)) - 1 / 3| < ε := by
  apply Farhat2026.value_bounds_arch <;> assumption
