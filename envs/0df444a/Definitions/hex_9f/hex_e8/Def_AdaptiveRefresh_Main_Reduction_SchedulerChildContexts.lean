-- Prove2me | Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T07:26:19.536177+00:00
-- url     : https://prove2.me/theorems/9fe891eb-253e-55d6-b5c6-3eeeb264380f
-- title:
--   Saved child contexts and the scheduler's park and mount instructions
-- statement:
--   The scheduler saves the registers a child can write together with its input metadata, and restores that state when the child resumes.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
import Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

namespace AdaptiveRefresh.Main.Reduction

private def destination : OnlineInstruction → Option (Bool × ℕ)
  | .core op => writtenRegister op
  | .inputNat dst _ | .updateNat dst _ => some (false,dst)
  | .inputReal dst _ | .updateReal dst _ | .uniform dst => some (true,dst)
  | .yield => none

/-- Register saves are proportional to the fixed programs, even if
a used register has a very large literal address. -/
def switchRegisters (decomposer child : OnlineProgram) : List (Bool × ℕ) :=
  ((decomposer ++ child).filterMap destination).eraseDups

structure RegistersSupported (regs : List (Bool × ℕ)) (q : ArithmeticState) : Prop where
  natural : ∀ i, (false,i) ∉ regs → q.nr i = 0
  real : ∀ i, (true,i) ∉ regs → q.rr i = 0

def switchRegistersWithStrength (decomposer child : OnlineProgram) : List (Bool × ℕ) :=
  ((true,2000) :: (true,2001) :: switchRegisters decomposer child).eraseDups

structure StoredChild (regs : List (Bool × ℕ)) (s q : ArithmeticState) : Prop where
  supported : RegistersSupported regs q
  natReg : ∀ r, (false,r) ∈ regs → s.nm (slotAddressOfRegister s r) = q.nr r
  realReg : ∀ r, (true,r) ∈ regs → s.rm (slotAddressOfRegister s r) = q.rr r
  natMem : (activeChildState s q.pc).nm = q.nm
  realMem : (activeChildState s q.pc).rm = q.rm
  live : q.halted = false

private def seedRealRegisterPrefix (r : ℕ) : List ArithmeticInstruction :=
  [.natConst 8 (savedRegisterCell r),.natAdd 0 56 8,.realConst 5 0,.realAdd 7 62 5]

def seedRealRegisterCode (r : ℕ) : List ArithmeticInstruction :=
  let pre := seedRealRegisterPrefix r
  pre ++ (contextMemoryCode true true).map (relocateBranch pre.length)

def atContext (s : ArithmeticState) (ctx : ℕ) : ArithmeticState :=
  {s with nr := Function.update s.nr 1 ctx}

def schedulerParkCode (base : ℕ) (regs : List (Bool × ℕ)) : List ArithmeticInstruction :=
  saveChildRegistersCode base regs ++ (metadataCode true).map (relocateBranch (base+14*regs.length))

def schedulerMountCode (base : ℕ) (regs : List (Bool × ℕ)) : List ArithmeticInstruction :=
  (metadataCode false).map (relocateBranch base) ++ restoreChildRegistersCode (base+24) regs

end AdaptiveRefresh.Main.Reduction


