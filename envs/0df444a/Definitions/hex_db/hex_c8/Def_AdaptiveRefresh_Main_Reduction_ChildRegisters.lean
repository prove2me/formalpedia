-- Prove2me | Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
-- name    : AdaptiveRefresh_Main_Reduction_ChildRegisters
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T21:03:37.58559+00:00
-- url     : https://prove2.me/theorems/dbc85a4f-63ec-5a24-a36b-51ccd25f07dd
-- title:
--   Saved registers and child address spaces for the expander scheduler
-- statement:
--   The layout uses even virtual cells for saved registers and odd cells for child data. The save and restore code moves the registers of one selected context.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def savedRegisterCell (reg : ℕ) : ℕ := 2 * reg

def childDataCell (address : ℕ) : ℕ := 2 * address + 1

def childDataAddressCode (reg : ℕ) : List ArithmeticInstruction :=
  [.natConst 5 1, .natAdd 0 (childReg reg) (childReg reg),
   .natAdd 0 0 5, .natAdd 0 0 56]

private def registerLoadPrelude (reg : ℕ) : List ArithmeticInstruction :=
  [.natConst 0 (savedRegisterCell reg), .natAdd 0 0 56]

private def registerLoadTail (realBank : Bool) (reg : ℕ) : List ArithmeticInstruction :=
  if realBank then [.realConst 5 0, .realAdd (childReg reg) 7 5]
  else [.natConst 5 0, .natAdd (childReg reg) 7 5]

def registerLoadCode (realBank : Bool) (reg : ℕ) : List ArithmeticInstruction :=
  registerLoadPrelude reg ++ (contextMemoryCode realBank false).map (relocateBranch 2) ++
    registerLoadTail realBank reg

private def registerStorePrelude (realBank : Bool) (reg : ℕ) : List ArithmeticInstruction :=
  [.natConst 0 (savedRegisterCell reg), .natAdd 0 0 56,
   if realBank then .realConst 5 0 else .natConst 5 0,
   if realBank then .realAdd 7 (childReg reg) 5 else .natAdd 7 (childReg reg) 5]

def registerStoreCode (realBank : Bool) (reg : ℕ) : List ArithmeticInstruction :=
  registerStorePrelude realBank reg ++
    (contextMemoryCode realBank true).map (relocateBranch 4)

private def naturalDestination : ArithmeticInstruction → Option ℕ
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ => some d
  | _ => none

private def realDestination : ArithmeticInstruction → Option ℕ
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ |
      .realDiv d _ _ | .realLoad d _ => some d
  | _ => none

def saveChildRegistersCode : ℕ → List (Bool × ℕ) → List ArithmeticInstruction
  | _, [] => []
  | pc, (realBank, reg) :: rest =>
    (registerStoreCode realBank reg).map (relocateBranch pc) ++
      saveChildRegistersCode (pc + 14) rest

private def slotAddressOfRegister (s : ArithmeticState) (reg : ℕ) : ℕ :=
  contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)

private def writeSavedRegister (s : ArithmeticState)
    (banks : (ℕ → ℕ) × (ℕ → ℝ)) (reg : Bool × ℕ) : (ℕ → ℕ) × (ℕ → ℝ) :=
  let a := slotAddressOfRegister s reg.2
  if reg.1 then (banks.1, Function.update banks.2 a (s.rr (childReg reg.2)))
  else (Function.update banks.1 a (s.nr (childReg reg.2)), banks.2)

def restoreChildRegistersCode : ℕ → List (Bool × ℕ) → List ArithmeticInstruction
  | _, [] => []
  | pc, (realBank, reg) :: rest =>
    (registerLoadCode realBank reg).map (relocateBranch pc) ++
      restoreChildRegistersCode (pc + 14) rest

end AdaptiveRefresh.Main.Reduction


