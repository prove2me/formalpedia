-- Prove2me | Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerCompiler
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T23:05:52.580303+00:00
-- url     : https://prove2.me/theorems/408b89f8-bdb5-5cc9-88ab-8b6c88d5b2c1
-- title:
--   Compilation of child programs for the expander scheduler
-- statement:
--   The compiler maps child instructions to the scheduler program, places the two child bodies before the coordinator, and records their return addresses.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
import Definitions.hex_d5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerControl

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def plainHooks : WrapperHooks := ⟨fun _ _ => [], []⟩

private def contextAccessBlock (offset : ℕ) (bank store : Bool) (addr value : ℕ) : OnlineProgram :=
  (childContextMemoryCode bank store addr value).map (fun op => .core (relocateBranch offset op)) ++
    (if store then (appendStoreLogCode bank addr).map .core else [])

def schedulerMemoryTicks (bits : ℕ) (store : Bool) : ℕ :=
  4*bits+13+(if store then 5 else 0)

def schedulerChildOp (entry : ℕ → ℕ) (coordinator pc : ℕ) : OnlineInstruction → OnlineProgram
  | .yield => childPauseCode (entry (pc+1)) coordinator
  | .core (.natLoad d a) => contextAccessBlock (entry pc) false false a d
  | .core (.realLoad d a) => contextAccessBlock (entry pc) true false a d
  | .core (.natStore a v) => contextAccessBlock (entry pc) false true a v
  | .core (.realStore a v) => contextAccessBlock (entry pc) true true a v
  | op => compileChildOp plainHooks entry (entry pc) op

private def width (op : OnlineInstruction) := (schedulerChildOp (fun _ => 0) 0 0 op).length

def schedulerChildEntry (start : ℕ) (P : OnlineProgram) (pc : ℕ) :=
  start + ((P.take pc).map width).sum

private def blocks (entry : ℕ → ℕ) (coord pc : ℕ) (ops : OnlineProgram) :=
  (ops.mapIdx fun i op => schedulerChildOp entry coord (pc+i) op).flatten

def compiledSchedulerChild (leading : OnlineProgram) (coord : ℕ) (P suffix : OnlineProgram) :=
  leading ++ blocks (schedulerChildEntry leading.length P) coord 0 P ++ [.core .halt] ++ suffix

private def childBody (start callback : ℕ) (P : OnlineProgram) : OnlineProgram :=
  blocks (schedulerChildEntry start P) callback 0 P ++ [.core .halt]

def schedulerBodyLength (P : OnlineProgram) : ℕ := (P.map width).sum + 1

/-- One physical program holds both algorithms. The decremental code
is shared by every piece. Both yields enter the same coordinator code
at the respective callback offsets. -/
def schedulerProgram (front decomposer child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ) : OnlineProgram :=
  let childStart := front.length + schedulerBodyLength decomposer
  let coordStart := childStart + schedulerBodyLength child
  front ++ childBody front.length (coordStart+onDecomposition) decomposer ++
    childBody childStart (coordStart+onChild) child ++ coordinator

private def returnTargets (start : ℕ) (P : OnlineProgram) : List ℕ :=
  (List.range (P.length+1)).map (schedulerChildEntry start P)

def schedulerReturnTargets (front : ℕ) (decomp child : OnlineProgram) : List ℕ :=
  (returnTargets front decomp ++ returnTargets (front+schedulerBodyLength decomp) child).mergeSort
    (fun x y => decide (x ≤ y))

end AdaptiveRefresh.Main.Reduction


