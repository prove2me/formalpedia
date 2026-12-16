-- Prove2me | Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerChildInputs
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T23:36:00.066832+00:00
-- url     : https://prove2.me/theorems/a08f199f-aac0-525d-b873-1a01df49e196
-- title:
--   Child input arrays and row-copy code for the scheduler
-- statement:
--   Relate the child's initial input and current update arrays to the scheduler's physical memory, and define the code that appends, copies and projects input rows.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
import Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def childInputOp (update bank : Bool) (dst addr : ℕ) : OnlineInstruction :=
  match update, bank with
  | false, false => .inputNat dst addr
  | false, true => .inputReal dst addr
  | true, false => .updateNat dst addr
  | true, true => .updateReal dst addr

def childInputBase (update bank : Bool) := if update then (if bank then 20 else 19) else (if bank then 18 else 17)

private def readChildArray (s : ArithmeticState) (pc : ℕ) (update bank : Bool) (dst addr : ℕ) :=
  let q := activeChildState s pc
  let base := childInputBase update bank
  let i := s.nr (childReg addr)
  if bank then {q with rr := Function.update q.rr dst (if i < s.nr (base+4) then s.rm (s.nr base+i) else 0)}
  else {q with nr := Function.update q.nr dst (if i < s.nr (base+4) then s.nm (s.nr base+i) else 0)}

structure ChildArray {α : Type*} (mem : ℕ → α) (base len : ℕ) (values : List α) : Prop where
  length_eq : len = values.length
  cells : ∀ i (hi : i < values.length), mem (base+i) = values[i]

/-- The two initial arrays and the current message are the same inputs that
the original child reads in its standalone execution. -/
structure ChildInputArrays (s : ArithmeticState) (n m : ℕ) (η : ℝ) (G : Graph)
    (msg : EncodedUpdate) : Prop where
  initN : ChildArray s.nm (s.nr 17) (s.nr 21) (initialNatInput n m G)
  initR : ChildArray s.rm (s.nr 18) (s.nr 22) (initialRealInput η G)
  updateN : ChildArray s.nm (s.nr 19) (s.nr 23) msg.1
  updateR : ChildArray s.rm (s.nr 20) (s.nr 24) msg.2
  reserved : ∀ j, 17 ≤ j → j ≤ 20 → s.nr j + s.nr (j+4) ≤ s.nr 56

/-- Append a decoded edge to the initial input of a decremental child.
The caller supplies its weight in real register 14 (one for a piece birth).
Registers 25 and 26 are the destination cursors. -/
def appendChildEdgeCode : List ArithmeticInstruction :=
  [.natConst 8 1,.natStore 25 13,.natAdd 25 25 8,.natStore 25 14,
   .natAdd 25 25 8,.natStore 25 15,.natAdd 25 25 8,.realStore 26 14,.natAdd 26 26 8]

/-- Translate a child's cached endpoints through its birth-time parent
array. The coordinator can discard the row when the endpoints coincide. -/
def projectCachedRowCode : List ArithmeticInstruction :=
  [.natConst 8 4,.natAdd 9 19 8,.natAdd 8 9 14,.natLoad 14 8,
   .natAdd 8 9 15,.natLoad 15 8]

/-- Copy either a parent-label array or the consecutive edge fields from
the decomposer's interleaved storage. Register 29 supplies the source stride. -/
def copyBirthFieldsCode : List ArithmeticInstruction :=
  [.natConst 8 0,.natConst 9 1,.natBranch 30 8 9 3,
   .natLoad 13 28,.natStore 25 13,.natAdd 28 28 29,.natAdd 25 25 9,
   .natSub 30 30 9,.jump 2]

end AdaptiveRefresh.Main.Reduction


