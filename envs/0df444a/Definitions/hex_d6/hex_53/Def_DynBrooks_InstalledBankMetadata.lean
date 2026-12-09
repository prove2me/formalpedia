-- Prove2me | Definitions.hex_d6.hex_53.Def_DynBrooks_InstalledBankMetadata
-- name    : DynBrooks_InstalledBankMetadata
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:25:54.175525+00:00
-- url     : https://prove2.me/theorems/d653521e-7d07-5c66-8fa3-952f0cc24319
-- title:
--   The native bank mutation prefix, counters and exit implement their exact word operations
-- statement:
--   The directory prefix reads the odd slot of a full-width key and divides the stored displacement by the packed stride to extract its compact row. The count block updates exactly the global and selected-bank counters with native word arithmetic. The final block clears all four transient metadata cells and jumps to its continuation. All other words and all intermediate program counters are accounted for.
-- source:
--   Physical address, population and continuation setup shared by the two concrete bank mutators. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges

namespace DynBrooks

/-- The selected odd bucket and its current compact row are recovered by the
actual directory prefix, the two physical counts are incremented or decremented
by the following block, and all four temporary metadata words are cleared at
the final jump. -/
def InstalledBankMetadataSpec : Prop :=
  (∀ (R B e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w) (pages : List ℕ),
    let x := PhysicalBankChanges.identify R B
    let row := PhysicalBankChanges.row R B
    let bucket := PhysicalBankChanges.bucket R B
    let q := directorySlot (s.mem 6).toNat
    0<w → s.pc=e → PackedCodeAt P e (x.emit e) → bankFits (sharedBankGuard R B) w pages.length →
    (s.mem q).toNat=2*sharedBankStride B*pageNumber pages q →
    let d := run P ω s x.size
    (d.mem bucket).toNat=q ∧ (d.mem row).toNat=pageNumber pages q ∧
    (∀ a, a≠0 → a≠14 → a≠18 → a≠row → a≠bucket → d.mem a=s.mem a) ∧
    ∀ u ≤ x.size, (run P ω s u).pc=e+u) ∧
  (∀ (R b e w : ℕ) (grow : Bool) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
    let x := PhysicalBankChanges.counterUpdate R b grow
    let a := packedCountReg R b
    let op := fun (v : BitVec w) => if grow then v+1 else v-1
    s.pc=e → PackedCodeAt P e (x.emit e) →
    let d := run P ω s x.size
    d.mem 28=op (s.mem 28) ∧ d.mem a=op (s.mem a) ∧
    (∀ j, j≠0 → j≠28 → j≠a → d.mem j=s.mem j) ∧ ∀ u ≤ x.size, (run P ω s u).pc=e+u) ∧
  ∀ (R B e done w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
    let x := PhysicalBankChanges.finish R B done
    let r := PhysicalBankChanges.row R B
    let q := PhysicalBankChanges.bucket R B
    let l := PhysicalBankChanges.last R B
    let p := PhysicalBankChanges.parent R B
    s.pc=e → PackedCodeAt P e (x.emit e) →
    let d := run P ω s 5
    d.pc=done ∧ d.mem r=0 ∧ d.mem q=0 ∧ d.mem l=0 ∧ d.mem p=0 ∧
    (∀ a, a≠r → a≠q → a≠l → a≠p → d.mem a=s.mem a) ∧
    (∀ u<5, (run P ω s u).pc=e+u)

end DynBrooks


