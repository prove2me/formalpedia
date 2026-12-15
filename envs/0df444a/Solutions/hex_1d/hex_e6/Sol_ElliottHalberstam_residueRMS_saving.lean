-- Prove2me | solution 1 for ElliottHalberstam.residueRMS_saving
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:31:08.988529+00:00
-- url     : https://prove2.me/submissions/445458e0-1890-4941-9526-f012ba027408

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare
import Theorems.hex_f5.hex_d0.Thm_ElliottHalberstam_absorb
import Theorems.hex_89.hex_32.Thm_ElliottHalberstam_smallConductorMass_saving
import Theorems.hex_74.hex_d3.Thm_ElliottHalberstam_diagonalRoot_saving
import Theorems.hex_fa.hex_b7.Thm_ElliottHalberstam_residueRMS_le

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {θ A : ℝ} (hθ : θ < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, residueRMS x q ≤ C * x / Real.log x ^ A := by
  obtain ⟨C, hC, hc⟩ := diagonalRoot_saving hθ hA
  obtain ⟨K, hK, hk⟩ := smallConductorMass_saving hA (by linarith : 0 ≤ A + A + 7)
  obtain ⟨U, hU, hu⟩ := absorb 2 hθ hA
  refine ⟨2 * (C + (K + 3 * U)), by positivity, fun x hx ↦ ?_⟩
  let D := ⌊Real.log x ^ (A + A + 7)⌋₊
  let Q := ⌊x ^ θ⌋₊
  have hx1 : 1 ≤ x := by linarith
  have hQ : (Q : ℝ) ≤ x ^ θ := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hQx : (Q : ℝ) ≤ x :=
    hQ.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hθ.le).trans_eq (Real.rpow_one x))
  have hD : (D : ℝ) ≤ Real.log x ^ (A + A + 7) :=
    Nat.floor_le (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hi : ∑ _q ∈ Icc 1 Q, 3 * Real.log x ^ 2 ≤ 3 * U * x / Real.log x ^ A := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    calc
      _ = 3 * (Real.log x ^ 2 * Q) := by ring
      _ ≤ 3 * (U * (x / Real.log x ^ A)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans (hu x hx)) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, 2 * (diagonalRoot x D q +
          (smallConductorMass x D q + 3 * Real.log x ^ 2)) := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨h1, h2⟩ := mem_Icc.mp hq
      have : NeZero q := ⟨by omega⟩
      exact residueRMS_le hx D ((Nat.cast_le.mpr h2).trans hQx)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
      have h := hc x hx
      change ∑ q ∈ Icc 1 Q, diagonalRoot x D q ≤ _ at h
      refine (mul_le_mul_of_nonneg_left (add_le_add h (add_le_add (hk x hx D Q hD hQx) hi))
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
      ring
