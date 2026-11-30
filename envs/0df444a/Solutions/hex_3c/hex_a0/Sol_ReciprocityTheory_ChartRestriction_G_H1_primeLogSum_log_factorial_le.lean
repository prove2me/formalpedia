-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_log_factorial_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:46:34.047705+00:00
-- url     : https://prove2.me/submissions/02ef4559-5157-4803-bfbc-c8e4e67fff5b

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution {N : ℕ} (hN : 1 ≤ N) :
    Real.log ((N.factorial : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * Real.log N - N + 1 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk : ((n:ℝ) + 1) * (Real.log n - Real.log ((n:ℝ) + 1)) ≤ -1 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (n:ℝ) / ((n:ℝ) + 1) from div_pos hx (by positivity))
      rw [Real.log_div hx.ne' (by positivity)] at h
      have e : ((n:ℝ) + 1) * ((n:ℝ) / ((n:ℝ) + 1) - 1) = -1 := by
        first
        | (field_simp; ring)
        | field_simp
      nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (n:ℝ) + 1 by positivity)]
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_ne_zero n))]
    nlinarith [ih, hk]
end ReciprocityTheory.ChartRestriction.G.H1
