-- Prove2me | Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T23:00:49.04552+00:00
-- url     : https://prove2.me/theorems/a6164991-f2bd-5038-8533-2625624cf015
-- title:
--   Store logging and affected-row replay for the expander scheduler
-- statement:
--   The log records writes by memory bank and child address, tracks its cursor, and identifies the output rows affected by the recorded writes.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_4d.hex_05.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedger
import Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def appendStoreLogCode (realBank : Bool) (address : ℕ) : List ArithmeticInstruction :=
  [.natAdd 42 (childReg address) (childReg address),.natConst 43 (if realBank then 1 else 0),
   .natAdd 42 42 43,.natStore 40 42,.natAdd 40 40 41]

def resetStoreLogCode : List ArithmeticInstruction :=
  [.natConst 8 0,.natAdd 40 38 8]

private def logPointerSetup : List ArithmeticInstruction :=
  [.natSub 41 4 1,.natAdd 41 41 41,.natAdd 41 41 41,.natAdd 41 41 41,
   .natConst 0 5,.natAdd 0 56 0]

def storeLogArenaCode : List ArithmeticInstruction :=
  [.natConst 0 1] ++ contextAddressCode.map (relocateBranch 1) ++ logPointerSetup ++
    contextAddressCode.map (relocateBranch 16) ++ [.natSub 38 4 1] ++ resetStoreLogCode

structure ChildLogConfigured (s : ArithmeticState) : Prop where
  active : 0 < s.nr 1
  stride : s.nr 41 = 8*2^s.nr 2
  cursor : ∃ i, s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i

private def encodeLoggedStore (store : Bool × ℕ) : ℕ :=
  2*store.2+(if store.1 then 1 else 0)

def ChildLogSegment (s t : ArithmeticState) (log : List (Bool × ℕ)) : Prop :=
  ∃ first : ℕ,
    s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) first ∧
      t.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) (first+log.length) ∧
      ∀ i : Fin log.length,
        t.nm (ledgerLogAddress (s.nr 2) (s.nr 56) (first+i.val)) = encodeLoggedStore log[i]

inductive ChildStoreTrace : ArithmeticState → List (Bool × ℕ) → ArithmeticState → Prop where
  | nil (s : ArithmeticState) : ChildStoreTrace s [] s
  | noStore {s u t : ArithmeticState} {log : List (Bool × ℕ)}
      (nat : u.nm = s.nm) (real : u.rm = s.rm) (rest : ChildStoreTrace u log t) :
      ChildStoreTrace s log t
  | natural {s u t : ArithmeticState} {log : List (Bool × ℕ)} (a v : ℕ)
      (nat : u.nm = Function.update s.nm a v) (real : u.rm = s.rm)
      (rest : ChildStoreTrace u log t) : ChildStoreTrace s ((false,a)::log) t
  | real {s u t : ArithmeticState} {log : List (Bool × ℕ)} (a : ℕ) (v : ℝ)
      (nat : u.nm = s.nm) (real : u.rm = Function.update s.rm a v)
      (rest : ChildStoreTrace u log t) : ChildStoreTrace s ((true,a)::log) t

def childStoreAt (op : ArithmeticInstruction) (s : ArithmeticState) : List (Bool × ℕ) :=
  match op with
  | .natStore addr _ => [(false,s.nr addr)]
  | .realStore addr _ => [(true,s.nr addr)]
  | _ => []

def markedChildRow (raw : Bool × ℕ) : Option ℕ :=
  if raw.1 then some raw.2 else if raw.2 = 0 then none else some ((raw.2-1)/3)

def changedChildRows (old new : ℕ) (log : List (Bool × ℕ)) : List ℕ :=
  List.range' (min old new) (max old new-min old new) ++ log.filterMap markedChildRow

end AdaptiveRefresh.Main.Reduction


