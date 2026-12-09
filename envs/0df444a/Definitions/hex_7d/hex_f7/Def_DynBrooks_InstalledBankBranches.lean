-- Prove2me | Definitions.hex_7d.hex_f7.Def_DynBrooks_InstalledBankBranches
-- name    : DynBrooks_InstalledBankBranches
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:34:56.625573+00:00
-- url     : https://prove2.me/theorems/7df73e5c-0654-5da6-8cf9-7f299bcb5d14
-- title:
--   Both concrete RAM bank tests select their correct branch at every positive word width
-- statement:
--   The native sign test and four-step zero test enter exactly the selected arm in any embedding program. Every arm and the shared skip jump are proved installed at the computed labels, the zero test changes only two working registers, and all test prefixes are accounted for.
-- source:
--   Native branch selection for existing or new pages, live or retired buckets, and the final moved-row repair. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges

namespace DynBrooks

/-- The selected negative arm begins after the skip jump, and the fallthrough
arm terminates at that jump. All labels are relative to the branch instruction
and all three instruction ranges are part of the installed parent block. -/
def BankBranchLabels (P : Program) (e : ℕ) (yes no : RelocatableBankBlock) : Prop :=
  PackedCodeAt P (e+1) (no.emit (e+1)) ∧
  P[e+1+no.size]?=some (.jmp (e+1+no.size+1+yes.size)) ∧
  PackedCodeAt P (e+1+no.size+1) (yes.emit (e+1+no.size+1))

/-- The linked sign branch and full-width zero test used by native bank writes.
The zero test allows register two as its source and uses only registers zero
and two as scratch. Both arms share the same jump-to-end convention. -/
def InstalledBankBranchesSpec : Prop :=
  (∀ (P : Program) (e r : ℕ) (yes no : RelocatableBankBlock) (w : ℕ)
    (ω : ℕ → BitVec w) (s : Config w), s.pc=e →
    PackedCodeAt P e ((RelocatableBankBlock.neg r yes no).emit e) →
    BankBranchLabels P e yes no ∧
    run P ω s 1 = {s with pc:=if (s.mem r).msb then e+1+no.size+1 else e+1}) ∧
  ∀ (P : Program) (e r : ℕ) (yes no : RelocatableBankBlock) (w : ℕ)
    (ω : ℕ → BitVec w) (s : Config w), 0<w → r≠0 → s.pc=e →
    PackedCodeAt P e ((RelocatableBankBlock.zero r yes no).emit e) →
    BankBranchLabels P (e+3) yes no ∧
    let d := run P ω s 4
    d.pc=(if s.mem r=0 then (e+3)+1+no.size+1 else (e+3)+1) ∧
    (∀ a, a≠0 → a≠2 → d.mem a=s.mem a) ∧
    (∀ u<4, (run P ω s u).pc=e+u)

end DynBrooks


