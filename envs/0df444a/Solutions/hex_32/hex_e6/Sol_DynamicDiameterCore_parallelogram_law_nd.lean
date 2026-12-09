-- Prove2me | solution 1 for DynamicDiameterCore.parallelogram_law_nd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:38:57.654512+00:00
-- url     : https://prove2.me/submissions/4333be63-5abf-444c-98ca-d31051690394

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E
import Theorems.hex_c5.hex_ae.Thm_DynamicDiameterCore_sumFin_add
import Theorems.hex_4e.hex_94.Thm_DynamicDiameterCore_sumFin_mul_left

open DynamicDiameterCore

theorem solution {d : Nat} (u v : Fin d → Int) :
    normSq (fun i => u i + v i) + normSq (fun i => u i - v i) =
      2 * normSq u + 2 * normSq v := by
  unfold normSq
  rw [← sumFin_add, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
  congr 1; funext i
  have h1 : (u i + v i) * (u i + v i) = u i * u i + 2 * (u i * v i) + v i * v i := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (v i) (u i)]; omega
  have h2 : (u i - v i) * (u i - v i) = u i * u i - 2 * (u i * v i) + v i * v i := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (v i) (u i)]; omega
  rw [h1, h2]; omega
