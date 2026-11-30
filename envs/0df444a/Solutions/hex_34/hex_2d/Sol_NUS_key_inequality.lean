-- Prove2me | solution 1 for NUS.key_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:24:39.917555+00:00
-- url     : https://prove2.me/submissions/dcadcdb4-ebc6-4011-9e3e-0f6334a926a7

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main
import Theorems.hex_6d.hex_b2.Thm_NUS_key_inequality_proof


set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p n : ℕ) (_ : Fact p.Prime) (S : MinimalNUS p n) (_ : S.Pairing),
        64 ≤ p →
        Real.log p ≤ C * (Real.sqrt n + n / Real.log p) * Real.log n := by
  exact key_inequality_proof
end NUS
