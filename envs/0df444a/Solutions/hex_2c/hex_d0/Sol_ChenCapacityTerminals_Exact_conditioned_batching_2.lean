-- Prove2me | solution 2 for ChenCapacityTerminals.Exact.conditioned_batching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:24.525033+00:00
-- url     : https://prove2.me/submissions/ed0ee2ee-16fa-449e-bfc0-d20272924166

import Definitions.hex_60.hex_1d.Def_CCT_XT_U3
import Theorems.hex_04.hex_ba.Thm_ChenCapacityTerminals_Exact_exists_lawfulExactOracle

set_option autoImplicit false

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.XV

theorem solution :
    (∃ O, LawfulExactOracle O) ∧
    ∃ (P : ExactProgram) (C : ℝ) (k B : ℕ),
      0 < C ∧ 0 < B ∧ BatchAlgorithm P C k B := by
  refine ⟨exists_lawfulExactOracle, ?_⟩
  obtain ⟨C, B, hC, hB, h⟩ := batch_algorithm_of_run _
    (batch_run init_ok enc_ok child_ok leaf_ok fin_ok)
  exact ⟨_, C, 0, B, hC, hB, h⟩
