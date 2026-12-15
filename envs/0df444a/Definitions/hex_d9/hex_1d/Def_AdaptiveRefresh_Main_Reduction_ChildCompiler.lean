-- Prove2me | Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
-- name    : AdaptiveRefresh_Main_Reduction_ChildCompiler
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T21:03:03.790894+00:00
-- url     : https://prove2.me/theorems/d91d6fd9-ae54-503f-b8f1-2a61626a0d64
-- title:
--   Child compilation and indexed reads for the expander scheduler
-- statement:
--   The child compiler maps a child's registers, memory, and instruction addresses into the wrapper. Its read code checks bounds before reading an indexed array.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def translateRowCode : List ArithmeticInstruction :=
  [.natConst 5 1, .natAdd 6 0 0, .natAdd 6 6 0, .natAdd 6 6 5,
   .natAdd 7 6 5, .natAdd 8 7 5, .natAdd 9 4 2, .natAdd 10 4 3,
   .natLoad 11 9, .natLoad 12 10, .realLoad 1 9, .realMul 2 1 0,
   .natStore 6 1, .natStore 7 11, .natStore 8 12, .realStore 0 2]

def classTableCode : List ArithmeticInstruction :=
  [.natConst 0 0, .natConst 1 1, .natConst 2 0,
   .natBranch 33 0 17 4, .natAdd 3 34 0, .natStore 3 2, .natConst 6 0,
   .natBranch 32 6 14 8, .natAdd 3 4 2, .natStore 3 6, .realStore 3 35,
   .natAdd 2 2 1, .natAdd 6 6 1, .jump 7,
   .realMul 35 35 36, .natAdd 0 0 1, .jump 3]

def rowIndexCode : List ArithmeticInstruction :=
  [.natConst 0 0, .natConst 1 1, .natAdd 2 27 1,
   .natBranch 25 0 12 4, .natStore 2 0, .natAdd 2 2 1, .natStore 2 0,
   .natAdd 2 2 1, .natStore 2 0, .natAdd 2 2 1, .natAdd 0 0 1, .jump 3]

def childReg (r : ℕ) := 64 + r

def virtualState (s : ArithmeticState) (pc : ℕ) : ArithmeticState :=
  {pc := pc
   nr := fun i => s.nr (childReg i)
   rr := fun i => s.rr (childReg i)
   nm := fun i => s.nm (s.nr 16 + i)
   rm := fun i => s.rm (s.nr 16 + i)
   halted := s.halted}

def childMemoryCode (realField store : Bool) (address value : ℕ) : List ArithmeticInstruction :=
  [.natAdd 31 16 (childReg address),
   match realField, store with
   | false, false => .natLoad (childReg value) 31
   | false, true => .natStore 31 (childReg value)
   | true, false => .realLoad (childReg value) 31
   | true, true => .realStore 31 (childReg value)]

def childMemoryOp (realField store : Bool) (address value : ℕ) : ArithmeticInstruction :=
  match realField, store with
  | false, false => .natLoad value address
  | false, true => .natStore address value
  | true, false => .realLoad value address
  | true, true => .realStore address value

def virtualReadCode (realField : Bool) (start base len dst address : ℕ) : List ArithmeticInstruction :=
  [.natBranch len (childReg address) (start+4) (start+1),
   .natAdd 31 base (childReg address),
   if realField then .realLoad (childReg dst) 31 else .natLoad (childReg dst) 31,
   .jump (start+5),
   if realField then .realConst (childReg dst) 0 else .natConst (childReg dst) 0]

structure WrapperHooks where
  afterStore : Bool → ℕ → OnlineProgram
  afterYield : OnlineProgram

private def rebase (base : ℕ) : OnlineInstruction → OnlineInstruction
  | .core (.natBranch x y a b) => .core (.natBranch x y (base+a) (base+b))
  | .core (.realBranch x y a b) => .core (.realBranch x y (base+a) (base+b))
  | .core (.jump t) => .core (.jump (base+t))
  | op => op

def compileChildOp (hooks : WrapperHooks) (entry : ℕ → ℕ) (start : ℕ) :
    OnlineInstruction → OnlineProgram
  | .core (.natConst d v) => [.core (.natConst (childReg d) v)]
  | .core (.natAdd d x y) => [.core (.natAdd (childReg d) (childReg x) (childReg y))]
  | .core (.natSub d x y) => [.core (.natSub (childReg d) (childReg x) (childReg y))]
  | .core (.realConst d v) => [.core (.realConst (childReg d) v)]
  | .core (.realAdd d x y) => [.core (.realAdd (childReg d) (childReg x) (childReg y))]
  | .core (.realSub d x y) => [.core (.realSub (childReg d) (childReg x) (childReg y))]
  | .core (.realMul d x y) => [.core (.realMul (childReg d) (childReg x) (childReg y))]
  | .core (.realDiv d x y) => [.core (.realDiv (childReg d) (childReg x) (childReg y))]
  | .core (.natBranch x y a b) => [.core (.natBranch (childReg x) (childReg y) (entry a) (entry b))]
  | .core (.realBranch x y a b) => [.core (.realBranch (childReg x) (childReg y) (entry a) (entry b))]
  | .core (.jump t) => [.core (.jump (entry t))]
  | .core .halt => [.core .halt]
  | .core (.natLoad d a) => (childMemoryCode false false a d).map .core
  | .core (.realLoad d a) => (childMemoryCode true false a d).map .core
  | .core (.natStore a v) => (childMemoryCode false true a v).map .core ++
      (hooks.afterStore false a).map (rebase (start+2))
  | .core (.realStore a v) => (childMemoryCode true true a v).map .core ++
      (hooks.afterStore true a).map (rebase (start+2))
  | .inputNat d a => (virtualReadCode false start 17 21 d a).map .core
  | .inputReal d a => (virtualReadCode true start 18 22 d a).map .core
  | .updateNat d a => (virtualReadCode false start 19 23 d a).map .core
  | .updateReal d a => (virtualReadCode true start 20 24 d a).map .core
  | .uniform d => [.uniform (childReg d)]
  | .yield => .yield :: hooks.afterYield.map (rebase (start+1))

def childBlockWidth (hooks : WrapperHooks) (op : OnlineInstruction) : ℕ :=
  (compileChildOp hooks (fun _ => 0) 0 op).length

def childEntry (start : ℕ) (hooks : WrapperHooks) (child : OnlineProgram) (pc : ℕ) : ℕ :=
  start + ((child.take pc).map (childBlockWidth hooks)).sum

def emitChildBlocks (hooks : WrapperHooks) (entry : ℕ → ℕ) : ℕ → OnlineProgram → OnlineProgram
  | _, [] => []
  | pc, op :: rest => compileChildOp hooks entry (entry pc) op ++ emitChildBlocks hooks entry (pc+1) rest

def compileChildProgram (init : OnlineProgram) (hooks : WrapperHooks) (child : OnlineProgram) : OnlineProgram :=
  init ++ emitChildBlocks hooks (childEntry init.length hooks child) 0 child

def reloadChildRow : List ArithmeticInstruction :=
  [.natConst 5 1, .natAdd 13 0 0, .natAdd 13 13 0, .natAdd 13 13 5,
   .natAdd 13 16 13, .natLoad 1 13, .natAdd 13 13 5, .natLoad 2 13,
   .natAdd 13 13 5, .natLoad 3 13, .natAdd 14 16 0, .realLoad 0 14]

def refreshTranslatedRow : List ArithmeticInstruction := reloadChildRow ++ translateRowCode

def mirrorStoreCore (realField : Bool) (address : ℕ) : List ArithmeticInstruction :=
  let a := childReg address
  if realField then
    [.natBranch 25 a (3 + refreshTranslatedRow.length) 1,
     .natConst 14 0, .natAdd 0 a 14] ++ refreshTranslatedRow
  else
    [.natConst 14 0, .natBranch a 14 2 5, .natLoad 13 16, .natStore 14 13,
     .jump (8 + refreshTranslatedRow.length), .natBranch a 26 6 (8 + refreshTranslatedRow.length),
     .natAdd 13 27 a, .natLoad 0 13] ++ refreshTranslatedRow

def mirrorAfterStore (realField : Bool) (address : ℕ) : OnlineProgram :=
  (mirrorStoreCore realField address).map .core

private def writtenRegister : ArithmeticInstruction → Option (Bool × ℕ)
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ => some (false,d)
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ |
    .realDiv d _ _ | .realLoad d _ => some (true,d)
  | _ => none

def onlineCoreCode (P : OnlineProgram) : List ArithmeticInstruction :=
  P.map fun op => match op with
    | .core instruction => instruction
    | _ => .halt

end AdaptiveRefresh.Main.Reduction


