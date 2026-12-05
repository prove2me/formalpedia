-- Prove2me | solution 1 for GlobalTheory.ThA.TorusJac.aT_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:05:41.421476+00:00
-- url     : https://prove2.me/submissions/7c3c14c2-8c91-4d37-ad48-da319c317c86

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
import Theorems.hex_68.hex_df.Thm_GlobalTheory_ThA_TorusJac_aT_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem solution {α : ℂ} (h : α ≠ 0) : aT k r α ∈ UH (Hpk k r) := by
  show (aT k r α)ᴴ * Hpk k r * aT k r α = Hpk k r
  rw [aT_eq, Matrix.diagonal_conjTranspose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hs : star α ≠ 0 := star_ne_zero.2 h
  have hi := i.isLt
  have hj := j.isLt
  simp only [Hpk, Pi.star_apply]
  by_cases h1 : i.val < r ∧ i.val + j.val = 2 * r + k
  · rw [if_pos h1]
    unfold dT
    rw [if_pos h1.1, if_neg (by omega), if_neg (by omega), show j.val - (r + k) = r - i.val by omega, star_pow,
      mul_one, mul_inv_cancel₀ (pow_ne_zero _ hs)]
  rw [if_neg h1]
  by_cases h2 : j.val < r ∧ i.val + j.val = 2 * r + k
  · rw [if_pos h2]
    unfold dT
    rw [if_pos h2.1, if_neg (by omega), if_neg (by omega), show i.val - (r + k) = r - j.val by omega, star_inv₀,
      star_pow, star_star, mul_one, inv_mul_cancel₀ (pow_ne_zero _ h)]
  rw [if_neg h2]
  by_cases h3 : r ≤ i.val ∧ i.val ≤ r + k ∧ i = j
  · rw [if_pos h3]
    obtain ⟨h3, h4, rfl⟩ := h3
    unfold dT
    rw [if_neg (show ¬ i.val < r by omega), if_pos h4, star_one, one_mul, mul_one]
  rw [if_neg h3, mul_zero, zero_mul]
