-- Prove2me | Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerPackedRows
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T22:36:14.280536+00:00
-- url     : https://prove2.me/theorems/375191e0-e52e-5be8-a119-f8fcf17a781f
-- title:
--   Packed row updates and child-output reads for the scheduler
-- statement:
--   The coordinator adapts packed insertions and deletions to its own address table. The row reader maps a child's edge and weight fields into physical memory.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_1a.hex_23.Def_AdaptiveRefresh_Main_Reduction_PackedWeightedGraph
import Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

def schedulerPackedInsert : List ArithmeticInstruction :=
  packedWeightedInsert.set 4 (.natAdd 6 30 0)

def schedulerPackedDelete : List ArithmeticInstruction :=
  (packedWeightedDelete.set 2 (.natAdd 6 30 0)).set 18 (.natAdd 18 32 0)

private def scratchPackedInstruction : ArithmeticInstruction → ArithmeticInstruction
  | .natConst d v => .natConst (64+d) v
  | .natAdd d x y => .natAdd (64+d) (64+x) (64+y)
  | .natSub d x y => .natSub (64+d) (64+x) (64+y)
  | .natLoad d a => .natLoad (64+d) (64+a)
  | .natStore a v => .natStore (64+a) (64+v)
  | .realLoad d a => .realLoad (64+d) (64+a)
  | .realStore a v => .realStore (64+a) (64+v)
  | _ => .halt

def scratchPackedInsert : List ArithmeticInstruction := schedulerPackedInsert.map scratchPackedInstruction

def scratchPackedDelete : List ArithmeticInstruction := schedulerPackedDelete.map scratchPackedInstruction

private def packedView (s : ArithmeticState) : ArithmeticState :=
  {s with nr := fun j => s.nr (64+j),rr := fun j => s.rr (64+j)}

private def supportedPacked : ArithmeticInstruction → Bool
  | .natConst .. | .natAdd .. | .natSub .. | .natLoad .. | .natStore .. | .realLoad .. | .realStore .. => true
  | _ => false

def recordChildStoreCode (bank : Bool) (address : ℕ) : List ArithmeticInstruction :=
  [.natStore 40 (64+address),.natAdd 40 40 41,
   .natConst 42 (if bank then 1 else 0),.natStore 40 42,.natAdd 40 40 41]

def physicalChildCell (s : ArithmeticState) (i : ℕ) :=
  contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell i)

def readContextRowCode : List ArithmeticInstruction :=
  [.natLoad 13 10,.natAdd 10 10 12,.natLoad 14 10,.natAdd 10 10 12,
   .natLoad 15 10,.natAdd 10 10 12,.realLoad 13 11,.natAdd 11 11 12]

def cachedRow (s : ArithmeticState) : Edge := ⟨s.nr 13,s.nr 14,s.nr 15,s.rr 13⟩

end AdaptiveRefresh.Main.Reduction


