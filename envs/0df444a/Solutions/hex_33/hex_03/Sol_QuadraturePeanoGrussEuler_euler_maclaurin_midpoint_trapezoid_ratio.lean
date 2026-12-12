-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.euler_maclaurin_midpoint_trapezoid_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:22:12.421258+00:00
-- url     : https://prove2.me/submissions/99311e95-1bbe-49c2-a201-0a934b692c49

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_d3.hex_1f.Thm_QuadraturePeanoGrussEuler_pos_pow_int

open QuadraturePeanoGrussEuler

theorem solution (k : Nat) (hk : 1 ≤ k) :
    0 < (2 : Int) ^ (2 * k - 1) - 1 ∧
    (2 : Int) ^ (2 * k - 1) - 1 < (2 : Int) ^ (2 * k - 1) ∧
    (checkBernMidRatio 1 = true ∧ checkBernMidRatio 2 = true ∧
     checkBernMidRatio 3 = true ∧ checkBernMidRatio 4 = true ∧
     checkBernMidRatio 5 = true) := by
  have hpow : 2 ≤ (2 : Int) ^ (2 * k - 1) := by
    have hsplit : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [hsplit]
    have hp : 1 ≤ (2 : Int) ^ (2 * k - 2) := by
      have hpos := pos_pow_int 2 (by omega) (2 * k - 2)
      omega
    have hmul : (2 : Int) ^ ((2 * k - 2) + 1) = (2 : Int) ^ (2 * k - 2) * 2 := by grind
    omega
  refine ⟨by omega, by omega, by decide⟩
