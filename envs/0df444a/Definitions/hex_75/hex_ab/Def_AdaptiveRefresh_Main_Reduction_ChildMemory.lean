-- Prove2me | Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
-- name    : AdaptiveRefresh_Main_Reduction_ChildMemory
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T21:11:36.309134+00:00
-- url     : https://prove2.me/theorems/75ab6b75-7a3e-53ef-ab94-88c6942023fb
-- title:
--   Child memory instructions and preserved state in the expander scheduler
-- statement:
--   The definitions translate a child load or store into context-relative memory operations, read the child's virtual state, and describe what the coordinator retains.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private registerLoadTail from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

namespace AdaptiveRefresh.Main.Reduction

private def dataPrelude (realBank store : Bool) (address value : ℕ) :=
  childDataAddressCode address ++
    (if store then [if realBank then .realConst 5 0 else .natConst 5 0,
                    if realBank then .realAdd 7 (childReg value) 5 else .natAdd 7 (childReg value) 5] else [])

private def dataTail (realBank store : Bool) (value : ℕ) : List ArithmeticInstruction :=
  if store then [] else registerLoadTail realBank value

def childContextMemoryCode (realBank store : Bool) (address value : ℕ) :=
  let pre := dataPrelude realBank store address value
  pre ++ (contextMemoryCode realBank store).map (relocateBranch pre.length) ++ dataTail realBank store value

def activeChildState (s : ArithmeticState) (pc : ℕ) : ArithmeticState :=
  {virtualState s pc with
    nm := fun i => contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)
    rm := fun i => contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)}

structure ChildRunFrame (s t : ArithmeticState) : Prop where
  control : ∀ j, (j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ 37 ≤ j ∧ j ≤ 38 ∨ j = 41 ∨ 56 ≤ j ∧ j < 64) →
    t.nr j = s.nr j
  cursor : ∃ records, t.nr 40 = s.nr 40+records*s.nr 41
  previousLog : ∀ i, 0 < s.nr 1 →
    contextAddress (s.nr 2) 0 (s.nr 56+8*i+5) < s.nr 40 →
    t.nm (contextAddress (s.nr 2) 0 (s.nr 56+8*i+5)) =
      s.nm (contextAddress (s.nr 2) 0 (s.nr 56+8*i+5))
  natCell : ∀ i < s.nr 56, t.nm i = s.nm i
  realCell : ∀ i < s.nr 56, t.rm i = s.rm i
  privateCell : ∀ ctx < 2^s.nr 2, ctx ≠ s.nr 1 → ∀ i,
    (ctx ≠ 0 ∨ ∀ k, i ≠ 8*k+5) →
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i

end AdaptiveRefresh.Main.Reduction


