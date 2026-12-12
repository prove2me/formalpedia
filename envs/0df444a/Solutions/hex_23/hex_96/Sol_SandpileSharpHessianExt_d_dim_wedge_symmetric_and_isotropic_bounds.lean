-- Prove2me | solution 1 for SandpileSharpHessianExt.d_dim_wedge_symmetric_and_isotropic_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:38:49.402596+00:00
-- url     : https://prove2.me/submissions/a8741cf5-c5f8-4842-8be3-fe53891833c5

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt
theorem solution
    (S c ε lam : Int) (hS : 1 ≤ S) (hε : 0 < ε) (h4c : 4 * c + ε < S) (hlam : 2 * lam < S) :
    ((-S < -2 * c) ∧ (-S < 2 * (-2 * c)) ∧ (-2 * S < -8 * c - 2 * ε) ∧ (0 < 2 * ε) ∧ (-S < -2 * c)) ∧
    (8 * c + 2 * ε < S → (-S < -8 * c - 2 * ε) ∧ (-S < 2 * ε)) ∧
    ((-2 * S < -lam - S) ∧ (-2 * S < -2 * lam - S) ∧ (-2 * S < -4 * lam)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun h => ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
