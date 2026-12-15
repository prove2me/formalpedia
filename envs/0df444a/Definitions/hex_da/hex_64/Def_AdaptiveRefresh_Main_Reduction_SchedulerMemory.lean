-- Prove2me | Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerMemory
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T20:39:47.083836+00:00
-- url     : https://prove2.me/theorems/da64477a-82c2-5c28-9e63-ea9b79d7d665
-- title:
--   Virtual memory layout for expander scheduler contexts
-- statement:
--   Each context occupies a residue class modulo a power of two. Address instructions compute that layout and use it for both natural and real memory.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a1.hex_71.Def_AdaptiveRefresh_Main_OnlineMachine

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def contextAddress (bits context address : ℕ) : ℕ :=
  address * 2 ^ bits + context

def contextAddressCode : List ArithmeticInstruction :=
  [.natConst 5 0, .natConst 6 1, .natAdd 4 0 5, .natAdd 3 2 5,
   .natBranch 3 5 8 5, .natAdd 4 4 4, .natSub 3 3 6, .jump 4,
   .natAdd 4 4 1]

private noncomputable def addressStep (tail : List ArithmeticInstruction) :
    ArithmeticState → ArithmeticState :=
  arithmeticStep (contextAddressCode ++ tail)

private def contextAccess (realBank store : Bool) : ArithmeticInstruction :=
  match realBank, store with
  | false, false => .natLoad 7 4
  | false, true => .natStore 4 7
  | true, false => .realLoad 7 4
  | true, true => .realStore 4 7

def contextMemoryCode (realBank store : Bool) : List ArithmeticInstruction :=
  contextAddressCode ++ [contextAccess realBank store]

def capacityBits (capacity : ℕ) : ℕ :=
  if capacity = 0 then 0 else capacity.log2 + 1

def capacityBitsCode : List ArithmeticInstruction :=
  [.natConst 1 1, .natConst 2 0, .natConst 3 1, .realConst 1 1, .realConst 2 0,
   .natBranch 1 0 6 10, .natAdd 1 1 1, .natAdd 2 2 3, .realAdd 2 2 1, .jump 5]

def contextBankView {A : Type*} (bank : ℕ → A) (offset bits context : ℕ) : ℕ → A :=
  fun address => bank (contextAddress bits context (offset + address))

structure ContextStore (A : Type*) where
  context : ℕ
  address : ℕ
  value : A

def executeContextStores {A : Type*} (offset bits : ℕ) (bank : ℕ → A)
    (stores : List (ContextStore A)) : ℕ → A :=
  stores.foldl (fun mem s =>
    Function.update mem (contextAddress bits s.context (offset + s.address)) s.value) bank

end AdaptiveRefresh.Main.Reduction


