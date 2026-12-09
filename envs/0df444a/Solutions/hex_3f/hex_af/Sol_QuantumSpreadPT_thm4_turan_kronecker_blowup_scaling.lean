-- Prove2me | solution 1 for QuantumSpreadPT.thm4_turan_kronecker_blowup_scaling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:03:30.635883+00:00
-- url     : https://prove2.me/submissions/36318389-f1da-4e14-b207-e667d5ebd11f

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem solution (a k : Int) :
    (2 * (2 * a * a * (k * (k - 1))) = 4 * (a * a * (k * (k - 1)))) ∧
    (2 * (3 * (3 - 1)) = 12 ∧ 2 * (4 * (4 - 1)) = 24 ∧ 2 * (5 * (5 - 1)) = 40) := by
  refine ⟨?_, by decide⟩
  rw [Int.mul_assoc 2 a a, Int.mul_assoc 2 (a * a) (k * (k - 1)), ← Int.mul_assoc 2 2 ((a * a) * (k * (k - 1)))]; rfl
