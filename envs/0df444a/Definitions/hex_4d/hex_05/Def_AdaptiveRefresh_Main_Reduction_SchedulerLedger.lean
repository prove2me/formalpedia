-- Prove2me | Definitions.hex_4d.hex_05.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedger
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerLedger
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T22:26:37.664416+00:00
-- url     : https://prove2.me/theorems/4d05d0c9-4573-5d3b-851b-6a4cbfe8e040
-- title:
--   Scheduler ledger addresses and lists of packed rows
-- statement:
--   Separate address classes store row fields, ownership and the write log. The per-piece lists connect the contracted rows that are currently installed.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def ledgerRowAddress (b offset slot index field : ℕ) : ℕ :=
  contextAddress b 0 (offset+32*contextAddress b slot index+8*field+1)

def ledgerOwnerAddress (b offset pos : ℕ) : ℕ :=
  contextAddress b 0 (offset+8*pos+3)

def ledgerLogAddress (b offset i : ℕ) : ℕ :=
  contextAddress b 0 (offset+8*i+5)

def LedgerNode (b offset address : ℕ) : Prop :=
  ∃ slot index, slot < 2^b ∧ address = ledgerRowAddress b offset slot index 0

private def ledgerRowTransform : List ArithmeticInstruction :=
  [.natAdd 0 4 4,.natAdd 0 0 0,.natAdd 0 0 0,.natAdd 0 0 0,.natAdd 0 0 0,
   .natAdd 0 56 0,.natConst 8 1,.natAdd 0 0 8]

def ledgerRowPointerCode : List ArithmeticInstruction :=
  contextAddressCode ++ ledgerRowTransform ++
    contextAddressCode.map (relocateBranch (contextAddressCode.length+ledgerRowTransform.length)) ++
    [.natSub 4 4 1]

def initializeLedgerHeadCode : List ArithmeticInstruction :=
  [.natAdd 46 45 41,.natStore 46 45,.natAdd 46 46 41,.natStore 46 45]

def linkLedgerRowCode : List ArithmeticInstruction :=
  [.natAdd 46 45 41,.natLoad 47 46,.natAdd 48 44 41,.natStore 48 47,
   .natAdd 48 48 41,.natStore 48 45,.natStore 46 44,
   .natAdd 49 47 41,.natAdd 49 49 41,.natStore 49 44]

def unlinkLedgerRowCode : List ArithmeticInstruction :=
  [.natAdd 46 44 41,.natLoad 47 46,.natAdd 46 46 41,.natLoad 48 46,
   .natAdd 49 48 41,.natStore 49 47,.natAdd 49 47 41,.natAdd 49 49 41,.natStore 49 48]

private def ledgerLinks (source : ℕ) (nodes : List ℕ) (target : ℕ) : List (ℕ × ℕ) :=
  match nodes with
  | [] => [(source,target)]
  | first::rest => (source,first)::ledgerLinks first rest target

def LedgerCycle (mem : ℕ → ℕ) (stride head : ℕ) (nodes : List ℕ) : Prop :=
  ∀ p ∈ ledgerLinks head nodes head,
    mem (p.1+stride) = p.2 ∧ mem (p.2+stride+stride) = p.1

end AdaptiveRefresh.Main.Reduction


