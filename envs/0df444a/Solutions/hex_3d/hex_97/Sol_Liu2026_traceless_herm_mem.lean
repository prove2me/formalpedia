-- Prove2me | solution 1 for Liu2026.traceless_herm_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:24:00.010654+00:00
-- url     : https://prove2.me/submissions/15116a93-9553-40ac-8e8f-63cb7baf97e7

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsHermitian)
    (ht : K.trace = 0) : Complex.I • K ∈ Hq := by
  have h10 : K 1 0 = (starRingEnd ℂ) (K 0 1) := by
    have := congrFun (congrFun hK 1) 0
    rw [Matrix.conjTranspose_apply] at this
    simpa using this.symm
  have h00 : (starRingEnd ℂ) (K 0 0) = K 0 0 := by
    have := congrFun (congrFun hK 0) 0
    rw [Matrix.conjTranspose_apply] at this
    simpa using this
  have h11 : K 1 1 = - K 0 0 := by
    rw [Matrix.trace_fin_two] at ht; linear_combination ht
  refine ⟨Complex.I * K 0 0, Complex.I * K 0 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11, h00]

end Liu2026

