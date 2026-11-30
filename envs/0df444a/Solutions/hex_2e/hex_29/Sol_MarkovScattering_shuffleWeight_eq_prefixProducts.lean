-- Prove2me | solution 1 for MarkovScattering.shuffleWeight_eq_prefixProducts
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:15:10.233474+00:00
-- url     : https://prove2.me/submissions/8ada286f-1d1e-4ec8-a683-3e1a67c10484

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Field.Basic
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle

/-!
# The two-sequence shuffle identity

This is Lemma 2.1 in `proofs/tree-theorem.md`. The two coordinates count the entries
used from the two sequences. Each interleaving is a lattice path with unit steps.
Grouping paths by their last step gives the recursion for their total weight.
-/

namespace MarkovScattering

variable {K : Type*} [Field K]

/-- Cancellation of the common factor at an interior lattice point. -/
private theorem shuffle_step (X Y P : K) (h : X + Y ≠ 0) :
    (X * P + Y * P) / (X + Y) = P := by
  apply (div_eq_iff h).2
  rw [← add_mul, mul_comm P]

private theorem mul_prefixProduct (x : ℕ → K) (n : ℕ) (h : x (n + 1) ≠ 0) :
    x (n + 1) * prefixProduct x (n + 1) = prefixProduct x n := by
  rw [prefixProduct, mul_left_comm, mul_inv_cancel₀ h, mul_one]

end MarkovScattering

set_option autoImplicit false

open MarkovScattering
open MarkovScattering
variable {K : Type*} [Field K]
theorem solution (x y : ℕ → K) (p q : ℕ)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (h : ∀ a ≤ p, ∀ b ≤ q, (a, b) ≠ (0, 0) → x a + y b ≠ 0) :
    shuffleWeight x y p q = prefixProduct x p * prefixProduct y q := by
  induction p generalizing q with
  | zero => simp [shuffleWeight_zero_left x y q hx, prefixProduct]
  | succ p ihp =>
      induction q with
      | zero => simp [shuffleWeight_zero_right x y (p + 1) hy, prefixProduct]
      | succ q ihq =>
          have hpx : x (p + 1) ≠ 0 := by
            simpa [hy] using h (p + 1) (by omega) 0 (by omega) (by simp)
          have hqy : y (q + 1) ≠ 0 := by
            simpa [hx] using h 0 (by omega) (q + 1) (by omega) (by simp)
          have hxy := h (p + 1) (by omega) (q + 1) (by omega) (by simp)
          have prevX : prefixProduct x p * prefixProduct y (q + 1) =
              x (p + 1) * (prefixProduct x (p + 1) * prefixProduct y (q + 1)) := by
            rw [← mul_assoc, mul_prefixProduct x p hpx]
          have prevY : prefixProduct x (p + 1) * prefixProduct y q =
              y (q + 1) * (prefixProduct x (p + 1) * prefixProduct y (q + 1)) := by
            rw [mul_left_comm, mul_prefixProduct y q hqy]
          rw [shuffleWeight,
            ihp (q + 1) (fun a ha b hb hab => h a (by omega) b hb hab),
            ihq (fun a ha b hb hab => h a ha b (by omega) hab),
            prevX, prevY, shuffle_step _ _ _ hxy]
