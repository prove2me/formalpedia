-- Prove2me | Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T22:55:27.434071+00:00
-- url     : https://prove2.me/theorems/5ef8d250-c1f2-51d9-bf2b-1d7180615698
-- title:
--   Child input allocation, metadata storage and row-index arithmetic
-- statement:
--   These instruction blocks allocate space for a child's inputs, save and restore the child's pointers and lengths, and compute the quotients used for packed row indexing.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
import Definitions.hex_76.hex_56.Def_VehicleRoutingSurvey_Routing_ArithmeticMachine

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Natural and real inputs use the same base in separate banks. Four
message cells follow, then the vertex-to-parent array. -/
def childInputCells (labels edges : ℕ) := 7+3*edges+labels

private def allocationCells : PieceEdit → ℕ
  | .create _ parents edges => childInputCells parents.length edges.length
  | _ => 0

/-- Inputs are the label count in 10, the edge count in 11, the capacity
in 14, the accuracy in real 14, and the allocation cursor in 58. -/
def allocateChildInputCode : List ArithmeticInstruction :=
  [.natConst 8 0,.natConst 9 1,.natAdd 17 58 8,.natAdd 18 58 8,
   .natStore 17 10,.realStore 18 14,.natAdd 13 17 9,.natStore 13 14,
   .natAdd 13 13 9,.natStore 13 11,.natAdd 22 11 9,.natAdd 21 22 22,.natAdd 21 21 22,
   .natAdd 19 17 21,.natAdd 20 19 8,.natConst 23 0,.natConst 24 0,
   .natConst 13 4,.natAdd 58 19 13,.natAdd 58 58 10]

/-- Each context retains four array pointers, four lengths and its return
address. Register 57 contains the base of the coordinator's metadata table. -/
def childMetadataRegisters : List ℕ := [17,18,19,20,21,22,23,24,54]

def metadataHead (s : ArithmeticState) : ℕ := s.nr 57 + 9*s.nr 1

def metadataAddressCode : List ArithmeticInstruction :=
  [.natConst 8 1,.natAdd 9 1 1,.natAdd 9 9 9,.natAdd 9 9 9,.natAdd 9 9 1,.natAdd 9 9 57]

private def metadataTransfers (store : Bool) (regs : List ℕ) : List ArithmeticInstruction :=
  regs.flatMap fun r => [if store then .natStore 9 r else .natLoad r 9,.natAdd 9 9 8]

def metadataCode (store : Bool) : List ArithmeticInstruction :=
  metadataAddressCode ++ metadataTransfers store childMetadataRegisters

private def smallDivisor (three : Bool) : ℕ := if three then 3 else 2

/-- Recover a small-divisor quotient by testing one bit at a time.
Registers 31 and 32 start with the numerator and a bound on the
number of quotient bits. Register 33 starts at zero. -/
def schedulerQuotientCode (three : Bool) : List ArithmeticInstruction :=
  [.natBranch 32 8 14 1,.natSub 32 32 9,.natAdd 33 33 33,.natAdd 10 33 9,.natAdd 11 10 10,
   .natAdd 11 11 (if three then 10 else 8),.natAdd 12 32 8,
   .natBranch 12 8 11 8,.natAdd 11 11 11,.natSub 12 12 9,.jump 7,
   .natBranch 11 31 12 13,.natAdd 33 10 8,.jump 0]

end AdaptiveRefresh.Main.Reduction


