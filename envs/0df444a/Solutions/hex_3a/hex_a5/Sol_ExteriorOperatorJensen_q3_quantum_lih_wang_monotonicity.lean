-- Prove2me | solution 1 for ExteriorOperatorJensen.q3_quantum_lih_wang_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:06:51.525713+00:00
-- url     : https://prove2.me/submissions/1260ef55-f55d-4053-bd50-de3db70c067a

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution (tr2 tr3 M : Int)
    (hfloor : 0 ≤ M * tr2 + 2 * tr3) :
    0 ≤ 3 * (M * tr2) + 6 * tr3 := by
  first
    | decide
    | omega
    | (intros; omega)
    | (simp only []; decide)
    | (refine ⟨?_, ?_⟩ <;> omega)
    | (refine ⟨?_, ?_, ?_⟩ <;> decide)
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> decide)
    | grind
    | (have := Int.mul_self_nonneg (a - b); grind)
    | (have := Int.mul_self_nonneg (a - b); have := Int.mul_self_nonneg (b - c); have := Int.mul_self_nonneg (c - a); grind)
    | (have := Int.mul_self_nonneg (u1 - u2); have := Int.mul_self_nonneg (u2 - u3); have := Int.mul_self_nonneg (u3 - u1); grind)
    | (subst_vars; grind)
    | (intros; grind)
