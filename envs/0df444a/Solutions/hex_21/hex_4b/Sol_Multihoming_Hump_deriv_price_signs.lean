-- Prove2me | solution 1 for Multihoming.Hump.deriv_price_signs
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:00.518301+00:00
-- url     : https://prove2.me/submissions/21058e4d-0d63-477b-a937-cf549d1e1dc0

import Definitions.hex_f2.hex_eb.Def_Multihoming_Hump_Model
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false

private theorem price_deriv (t e μ : ℝ) (hne : 2 * t - μ ≠ 0) :
    HasDerivAt (fun x => Multihoming.Thresholds.pM t x e)
      (((t - 2 * μ - e) * (2 * t - μ) + (t - μ) * (μ + e)) / (2 * t - μ) ^ 2) μ := by
  unfold Multihoming.Thresholds.pM
  convert (((hasDerivAt_const μ t).sub (hasDerivAt_id μ)).mul
    ((hasDerivAt_id μ).add_const e)).div
    ((hasDerivAt_const μ (2 * t)).sub (hasDerivAt_id μ)) hne using 1 <;>
    first
    | rfl
    | ((try dsimp) <;> (try field_simp [hne]) <;> ring)

theorem solution (t e : ℝ) (ht : 0 < t) (he0 : 0 ≤ e) (he : e < 2 * t) :
    (∃ d : ℝ, HasDerivAt (fun μ => Multihoming.Thresholds.pM t μ e) d 0 ∧ 0 < d) ∧
    (∃ d : ℝ, HasDerivAt (fun μ => Multihoming.Thresholds.pM t μ e) d t ∧ d < 0) := by
  constructor
  · refine ⟨_, price_deriv t e 0 (by linarith), ?_⟩
    apply div_pos
    · nlinarith [mul_pos ht (sub_pos.mpr he)]
    · exact sq_pos_of_ne_zero (by linarith)
  · refine ⟨_, price_deriv t e t (by linarith), ?_⟩
    apply div_neg_of_neg_of_pos
    · nlinarith [mul_nonneg (le_of_lt ht) he0, sq_pos_of_pos ht]
    · exact sq_pos_of_ne_zero (by linarith)
