-- Prove2me | Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T23:18:04.829834+00:00
-- url     : https://prove2.me/theorems/0803d5e1-d498-5a37-8a14-b9b463a3abf7
-- title:
--   Packed output edits and their ledger position invariant
-- statement:
--   These arithmetic blocks insert and erase packed output rows while updating the ledger entries that map positions to row owners.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_4d.hex_05.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedger
import Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows
import Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

private def ownerAddressInput : List ArithmeticInstruction :=
  [.natAdd 0 0 0,.natAdd 0 0 0,.natAdd 0 0 0,.natAdd 0 56 0,.natConst 8 3,.natAdd 0 0 8]

/-- Register zero is a one-based packed position. Return the address
holding that position's row node in register four. -/
def ledgerOwnerPointerCode : List ArithmeticInstruction :=
  ownerAddressInput ++ contextAddressCode.map (relocateBranch ownerAddressInput.length) ++ [.natSub 4 4 1]

private def packedRowInput : List ArithmeticInstruction :=
  [.natConst 64 0,.natConst 65 1,.natAdd 67 13 64,.natAdd 72 14 64,.natAdd 73 15 64,
   .natAdd 94 44 64,.realConst 65 0,.realAdd 64 13 65]

private def placeCode (base : ℕ) (code : List ArithmeticInstruction) :=
  code.map (relocateBranch base)

/-- Append the contracted row cached in registers 13–15 and link its
node (r44) to the selected piece's sentinel (r45). -/
def appendLedgerOutputCode (base : ℕ) : List ArithmeticInstruction :=
  let beforeOwner := packedRowInput ++ scratchPackedInsert ++ [.natLoad 0 64]
  beforeOwner ++ placeCode (base+beforeOwner.length) ledgerOwnerPointerCode ++
    [.natStore 4 44] ++ linkLedgerRowCode

private def eraseLedgerPrepareCode (base : ℕ) : List ArithmeticInstruction :=
  let beforeVictim : List ArithmeticInstruction := [.natConst 64 0,.natConst 65 1,.natLoad 0 44]
  let beforeTail := beforeVictim ++ placeCode (base+beforeVictim.length) ledgerOwnerPointerCode ++
    [.natAdd 50 4 64,.natLoad 0 64]
  beforeTail ++ placeCode (base+beforeTail.length) ledgerOwnerPointerCode ++
    [.natLoad 96 4,.natStore 50 96,.natAdd 94 44 64]

/-- Remove the visible row belonging to r44, including when the final
packed row came from a different piece. The reverse pointer follows
that row into the hole, and the piece lists are otherwise untouched. -/
def eraseLedgerOutputCode (base : ℕ) : List ArithmeticInstruction :=
  eraseLedgerPrepareCode base ++ scratchPackedDelete ++ unlinkLedgerRowCode

def LedgerPositions (node : ℕ → Prop) (owner : ℕ → ℕ) (s : ArithmeticState) : Prop :=
  ∀ a i, node a → (s.nm a = i+1 ↔ i < s.nm 0 ∧ s.nm (owner (i+1)) = a)

end AdaptiveRefresh.Main.Reduction


