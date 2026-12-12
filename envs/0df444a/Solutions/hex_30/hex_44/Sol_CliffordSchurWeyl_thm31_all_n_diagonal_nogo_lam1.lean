-- Prove2me | solution 1 for CliffordSchurWeyl.thm31_all_n_diagonal_nogo_lam1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:35:06.021332+00:00
-- url     : https://prove2.me/submissions/88315566-67d2-41d3-9176-e0e0a11335bc

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_56.hex_67.Thm_CliffordSchurWeyl_sq_nonneg

open CliffordSchurWeyl

theorem solution (d : Int) (hd : 8 ≤ d) :
    ((d - 3) * (d * d - 2 * d - 2) - d * (d - 2) = d * d * d - 6 * (d * d) + 6 * d + 6) ∧
    0 < d * d * d - 6 * (d * d) + 6 * d + 6 := by
  refine ⟨?_, ?_⟩
  · simp only [Int.sub_mul, Int.mul_sub]
    have c1 : d * (d * d) = d * d * d := by ac_rfl
    have c2 : d * (2 * d) = 2 * (d * d) := by ac_rfl
    rw [c1, c2]; omega
  · have hrew : d * d * d - 6 * (d * d) + 6 * d + 6 =
                (d * d) * (d - 6) + 6 * d + 6 := by
      rw [Int.mul_sub]
      have c1 : d * d * 6 = 6 * (d * d) := Int.mul_comm _ _
      rw [c1]
    rw [hrew]
    have h1 : 0 ≤ (d * d) * (d - 6) := Int.mul_nonneg (sq_nonneg d) (by omega)
    omega
