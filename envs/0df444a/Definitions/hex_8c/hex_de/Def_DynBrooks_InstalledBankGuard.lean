-- Prove2me | Definitions.hex_8c.hex_de.Def_DynBrooks_InstalledBankGuard
-- name    : DynBrooks_InstalledBankGuard
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:00:42.217906+00:00
-- url     : https://prove2.me/theorems/8cde4d55-4b55-5d1a-afff-2f1890500da1
-- title:
--   Exact in-program overflow guard for compact sparse-bank insertion
-- statement:
--   The actual capacity guard embedded as the first block of the fixed insertion code computes exactly the capacity predicate for the next support size. Success advances to the following code with bank words intact. Failure reaches the installed halt and permanently prevents completion, establishing the whole ordinary insertion execution result on this branch.
-- source:
--   Concrete overflow and fallthrough branches for the public fixed insertion program. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges

namespace DynBrooks

open Classical

/-- The actual branch installed at the start of the fixed insertion program
checks the next population before changing any represented bank word. On a
failed guard it reaches a literal physical halt and remains there forever.
On success it advances to the following code with bank data intact. -/
def InstalledBankGuardSpec : Prop :=
  (∀ (P : Program) (entry R B : ℕ), PackedCodeAt P entry ((PhysicalBankChanges.guard R B).emit entry) →
    ∀ (w z : ℕ) (ω : ℕ → BitVec w) (s : Config w), 0<w → s.pc=entry → s.mem 28=BitVec.ofNat w z →
    bankFits (sharedBankGuard R B) w z →
    let good := bankFits (sharedBankGuard R B) w (z+1)
    let prepLen := (packedLiteral 12 (sharedBankGuard R B)).length
    let t := prepLen + (if good then 8 else 7)
    (∀ i<t, ¬IsCompleted P (run P ω s i)) ∧
    (∀ i≤t, let y := run P ω s i
      y.input=s.input ∧ y.output=s.output ∧ y.coinPos=s.coinPos ∧
      (∀ a, a≠0 → a≠2 → a≠4 → a≠8 → a≠12 → y.mem a=s.mem a) ∧
      DynApproxIdx.Main.usedCells y ≤ DynApproxIdx.Main.usedCells s+5) ∧
    (if good then (run P ω s t).pc=entry+(PhysicalBankChanges.guard R B).size
     else P[(run P ω s t).pc]?=some .halt ∧ (∀ j, run P ω s (t+j)=run P ω s t) ∧
       ∀ j, ¬IsCompleted P (run P ω s j))) ∧
  ∀ (R B b entry done w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ × ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    1<w → s.pc=entry → PackedCodeAt P entry (PhysicalBankChanges.code R B true b entry done) →
    let k := (s.mem 6).toNat
    let v := s.mem 10
    cells (b,k)=0 → v≠0 → ¬bankFits (sharedBankGuard R B) w (cells.update (b,k) v).support.card →
    (∀ j, ¬IsCompleted P (run P ω s j)) ∧
      bankWriteResult R B (PhysicalBankChanges.factor R B) P ω s done cells (cells.update (b,k) v)

end DynBrooks


