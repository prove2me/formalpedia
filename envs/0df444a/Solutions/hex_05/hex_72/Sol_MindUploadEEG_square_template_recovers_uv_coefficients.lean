-- Prove2me | solution 1 for MindUploadEEG.square_template_recovers_uv_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:58.633958+00:00
-- url     : https://prove2.me/submissions/60cdbfaf-03a1-4c8e-8bfd-e973f6f28ed2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem solution (a b : ℤ) (nano : Bool) :
    let f : Fin 32 → ℤ := fun i => if i.val % 8 < 4 then 1 else -1
    let g : Fin 32 → ℤ := fun i => if i.val % 16 < 8 then 1 else -1
    let m : ℤ := if nano then 1000 else 1
    let sample : Fin 32 → ℤ := fun i => m * (a * f i + b * g i)
    (∑ i, sample i * f i) / (32 * m) = a ∧
      (∑ i, sample i * g i) / (32 * m) = b := by
  cases nano <;>
    norm_num [Fin.sum_univ_succ] <;>
    constructor <;>
    apply Int.ediv_eq_of_eq_mul_right (by norm_num) <;>
    ring

#print axioms solution
