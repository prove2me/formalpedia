-- Prove2me | solution 1 for SunflowerBehrendV2.IntVec.cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:53:32.415126+00:00
-- url     : https://prove2.me/submissions/6f62a6d0-5e24-4bd0-a77f-389cb6022001

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_9d.hex_e5.Thm_SunflowerBehrendV2_IntVec_dot_comm
import Theorems.hex_d0.hex_a0.Thm_SunflowerBehrendV2_IntVec_dot_vscale_left
import Theorems.hex_c4.hex_ca.Thm_SunflowerBehrendV2_IntVec_sqNorm_nonneg
import Theorems.hex_34.hex_ec.Thm_SunflowerBehrendV2_IntVec_sqNorm_vscale
import Theorems.hex_d2.hex_3e.Thm_SunflowerBehrendV2_IntVec_sqNorm_vsub_expand

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {m : Nat} (x y : IntVec m) :
    dot x y * dot x y ≤ sqNorm x * sqNorm y := by
  induction x with
  | nil => cases y; exact Int.le_refl 0
  | cons a rest ih =>
      cases y with | cons b rest' =>
      have hih := ih rest'
      unfold sqNorm at hih ⊢
      simp only [dot]
      have hcross : 2 * (a * b) * dot rest rest' ≤
          (a * a) * dot rest' rest' + (b * b) * dot rest rest := by
        have hlag : 0 ≤ sqNorm (vsub (vscale a rest') (vscale b rest)) := sqNorm_nonneg _
        rw [sqNorm_vsub_expand, sqNorm_vscale, sqNorm_vscale, dot_vscale_left,
            dot_comm rest' (vscale b rest), dot_vscale_left] at hlag
        unfold sqNorm at hlag
        have hcomm : 2 * (a * (b * dot rest rest')) = 2 * (a * b) * dot rest rest' := by
          rw [← Int.mul_assoc a b, ← Int.mul_assoc 2]
        omega
      have hexpL : (a * b + dot rest rest') * (a * b + dot rest rest') =
          (a * a) * (b * b) + 2 * (a * b) * dot rest rest' + dot rest rest' * dot rest rest' := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have ha : (a * b) * (a * b) = (a * a) * (b * b) := by
          calc (a * b) * (a * b) = a * (b * (a * b)) := Int.mul_assoc _ _ _
            _ = a * ((b * a) * b) := by rw [← Int.mul_assoc b]
            _ = a * ((a * b) * b) := by rw [Int.mul_comm b a]
            _ = a * (a * (b * b)) := by rw [Int.mul_assoc a]
            _ = (a * a) * (b * b) := (Int.mul_assoc _ _ _).symm
        have hc : dot rest rest' * (a * b) = (a * b) * dot rest rest' := Int.mul_comm _ _
        have h2 : 2 * (a * b) * dot rest rest' = (a * b) * dot rest rest' + (a * b) * dot rest rest' := by
          rw [Int.mul_assoc, Int.two_mul]
        omega
      have hexpR : (a * a + dot rest rest) * (b * b + dot rest' rest') =
          (a * a) * (b * b) + (a * a) * dot rest' rest' + (b * b) * dot rest rest +
          dot rest rest * dot rest' rest' := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hc : dot rest rest * (b * b) = (b * b) * dot rest rest := Int.mul_comm _ _
        omega
      omega
