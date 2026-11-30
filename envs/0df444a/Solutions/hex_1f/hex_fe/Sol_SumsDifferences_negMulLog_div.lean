-- Prove2me | solution 1 for SumsDifferences.negMulLog_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:07.317974+00:00
-- url     : https://prove2.me/submissions/9ab2fe82-49f5-4431-b49c-7b51b2d75766

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]
namespace SumsDifferences
theorem _root_.solution {k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    Real.negMulLog (k / n) = (k / n) * (Real.log n - Real.log k) := by
  rw [Real.negMulLog, Real.log_div (ne_of_gt hk) (ne_of_gt hn)]
  ring
end SumsDifferences
