-- Prove2me | solution 1 for KStar.Choice.levelSnd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:36:49.553035+00:00
-- url     : https://prove2.me/submissions/a72dd8d8-8023-43a3-95eb-2d5e60a34b37

import Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
import Definitions.hex_f6.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LevelEqThreeFiveIff
import Definitions.hex_ac.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCInhab
import Theorems.hex_9f.hex_4f.Thm_KStar_Choice_isLevelPair_least


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open KStar KStar.Choice
namespace KStar.Choice
theorem _root_.solution {N : ℕ} (hN : N ≠ 0) {z : ℝ} (hz : 4 * N + 8 < z) :
    (levelSnd N : ℝ) ≤ z ∧ ∀ l : ℕ, z / 2 < Real.log l → levelSnd N < l := by
  have h1 : levelSnd N ≤ 4 * N + 8 := by
    have := (isLevelPair_least hN).2.2.1
    omega
  have h2 : (levelSnd N : ℝ) ≤ 4 * N + 8 := by exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨by linarith, fun l hl => ?_⟩
  have hl0 : (0 : ℝ) < l := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · simp only [Nat.cast_zero, Real.log_zero] at hl
      linarith
    · exact_mod_cast h
  have h3 : Real.exp (z / 2) < l := (Real.lt_log_iff_exp_lt hl0).1 hl
  have h4 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ z / 2 by linarith)
  have h5 : (levelSnd N : ℝ) < l := by nlinarith
  exact_mod_cast h5
end KStar.Choice
