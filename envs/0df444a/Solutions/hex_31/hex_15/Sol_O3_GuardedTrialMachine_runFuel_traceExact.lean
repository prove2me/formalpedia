-- Prove2me | solution 1 for O3.GuardedTrialMachine.runFuel_traceExact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:07.266771+00:00
-- url     : https://prove2.me/submissions/109cc511-bc3c-4d2d-8c7e-a3d78f3cd1d5

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Theorems.hex_1b.hex_b5.Thm_O3_traceExact_append
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
namespace GuardedTrialMachine
theorem _root_.solution {d : ℕ}
    (machine : GuardedTrialMachine d) (oracle : PairOracle d)
    {fuel : ℕ} {state : machine.State} {history : OracleTrace d}
    (hhistory : TraceExact oracle history) {report : TrialReport d}
    (hrun : machine.runFuel oracle fuel state history = some report) :
    TraceExact oracle report.observations := by
  induction fuel generalizing state history with
  | zero => simp [GuardedTrialMachine.runFuel] at hrun
  | succ fuel ih =>
      rw [GuardedTrialMachine.runFuel] at hrun
      cases haction : machine.action state with
      | finish guards outcome =>
          simp [haction] at hrun
          subst report
          exact hhistory
      | query x next =>
          simp [haction] at hrun
          apply ih (traceExact_append hhistory ?_) hrun
          intro o ho
          simp at ho
          subst o
          rfl
end GuardedTrialMachine
end O3
