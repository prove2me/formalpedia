-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_raabe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:57:32.361077+00:00
-- url     : https://prove2.me/submissions/9f8dea7f-83d0-499f-bb46-676acbf01fb7

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution (p : ℕ) (hp : 0 < p) (j : ℕ) (y : ℚ) :
    ∑ k ∈ range p, (Polynomial.bernoulli j).eval ((y + k) / p) =
      (p : ℚ) ^ ((1 : ℤ) - j) * (Polynomial.bernoulli j).eval y := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hcast : ∀ x : ℚ, bernoulliFun j (x : ℝ) = (((Polynomial.bernoulli j).eval x : ℚ) : ℝ) := fun x => by
    rw [bernoulliFun, Polynomial.eval_map, ← eq_ratCast (algebraMap ℚ ℝ) x, Polynomial.eval₂_at_apply,
      eq_ratCast]
  have key := bernoulliFun_mul j hp.ne' ((y : ℝ) / p)
  rw [show (p : ℝ) * ((y : ℝ) / p) = y by field_simp] at key
  have h2 : ∑ k ∈ range p, bernoulliFun j (((y + k) / p : ℚ) : ℝ) =
      (p : ℝ) ^ ((1 : ℤ) - j) * bernoulliFun j (y : ℝ) := by
    have e : ∀ k : ℕ, (((y + k) / p : ℚ) : ℝ) = (y : ℝ) / p + k / p := fun k => by push_cast; ring
    simp only [e]
    rw [key, zpow_sub₀ hp0, zpow_one, zpow_natCast]
    field_simp
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_sum, Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast]
  simp only [← hcast]
  exact h2
end GlobalTheory.EisDist
