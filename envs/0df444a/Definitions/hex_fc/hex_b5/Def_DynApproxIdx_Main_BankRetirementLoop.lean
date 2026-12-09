-- Prove2me | Definitions.hex_fc.hex_b5.Def_DynApproxIdx_Main_BankRetirementLoop
-- name    : DynApproxIdx_Main_BankRetirementLoop
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:59:30.541831+00:00
-- url     : https://prove2.me/theorems/fcb584ad-3779-5443-a676-e7a4bd64ee1a
-- title:
--   Native quota-limited sweeping of the outgoing sparse bank
-- statement:
--   At the beginning of each retirement round the program measures current occupancy, copies the fixed per-round quota, and decrements two signed-safe counters. Each loop iteration removes one occupied address from exactly the retiring bank. The specification covers the numerical charge and every instruction prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Appendix A and its explicit incremental reclamation formalization.

import Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine
import Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep

namespace DynApproxIdx.Main

open DynBrooks

/-- Measure the retired bank, copy its round quota, and count both down. Each
successful iteration removes one actual occupied address. Either counter can
terminate the sweep without scanning empty entries. Core registers 2,3,4 contain
the quota, zero, and one. Registers 0 and 1 are scratch. -/
def retirementBankCode (b entry : ℕ) : BankProgram :=
  [.count b 0,.core (.add 1 2 3),
   .core (.sub 0 0 4),.core (.bltz 0 (entry+8)),
   .core (.sub 1 1 4),.core (.bltz 1 (entry+8)),
   .pop b,.core (.jmp (entry+2))]

/-- Every intervening state costs at most the initial number of cells. Exactly
the round's scheduled number of occupied cells is erased, within a number of
instructions linear in that number even when the bank was already empty. -/
def RetirementBankSpec : Prop :=
  ∀ (L : BankProgram) (b entry : ℕ),
    (∀ i < 8, L[entry+i]? = (retirementBankCode b entry)[i]?) →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : BankConfig w) (m q r : ℕ),
    0 < w → m+1 < 2^(w-1) → c.cpu.pc = entry →
    c.cpu.mem 2 = BitVec.ofNat w (sweepQuota m q) → c.cpu.mem 3 = 0 → c.cpu.mem 4 = 1 →
    (bankKeys c b).card = m-sweptSlots m q r →
    let work := sweptSlots m q (r+1)-sweptSlots m q r
    ∃ t, 6*work+4 ≤ t ∧ t ≤ 6*work+6 ∧
      let d := bankRun L ω c t
      d.cpu.pc = entry+8 ∧ (bankKeys d b).card = m-sweptSlots m q (r+1) ∧
      d.cells.support.card + work = c.cells.support.card ∧
      (∀ j ≠ b, ∀ a, d.cells (j,a)=c.cells (j,a)) ∧
      (∀ a ≥ 2, d.cpu.mem a=c.cpu.mem a) ∧ d.cpu.input=c.cpu.input ∧
      d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧
      ∀ a ≤ t, (bankRun L ω c a).cells.support.card ≤ c.cells.support.card

end DynApproxIdx.Main


