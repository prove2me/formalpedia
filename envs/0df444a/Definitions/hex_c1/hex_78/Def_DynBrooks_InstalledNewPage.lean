-- Prove2me | Definitions.hex_c1.hex_78.Def_DynBrooks_InstalledNewPage
-- name    : DynBrooks_InstalledNewPage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:22:52.901833+00:00
-- url     : https://prove2.me/theorems/c1782a24-4d15-53c1-980a-d936e14aeae8
-- title:
--   The actual RAM allocation constructs the new compact row and initializes every bank
-- statement:
--   Executing the fresh-page allocation code in the original insertion program sets the page count, real odd directory displacement, header, selected-row argument and one local-minimum word per bank. All unmentioned physical cells are preserved, including empty payloads and caches. This holds for every admissible bank family and word width, with exact program counters throughout.
-- source:
--   Full concrete allocation block in the remaining fresh-bucket insertion case. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_ea.hex_5f.Def_DynBrooks_NativeWordActions

namespace DynBrooks

/-- On a prepared fresh bucket the emitted allocation writes the page count,
its one odd directory entry, the new physical header, the recorded row, and
the largest unsigned local minimum in each bank. Every other data word is
preserved, so payloads and physical caches in the new row keep their zero
initialization. -/
def InstalledNewPageSpec : Prop :=
  ∀ (R B e w n : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let r := PhysicalBankChanges.row R B
    let bucket := PhysicalBankChanges.bucket R B
    let q := (s.mem bucket).toNat
    let x := PhysicalBankChanges.allocate R B
    0<B → s.pc=e → PackedCodeAt P e (x.emit e) → s.mem 30=BitVec.ofNat w n →
    q%2=1 → bankFits (sharedBankGuard R B) w (n+1) →
    let d := run P ω s x.size
    d.mem 30=BitVec.ofNat w (n+1) ∧ d.mem r=BitVec.ofNat w (n+1) ∧
    (d.mem q).toNat=2*sharedBankStride B*(n+1) ∧ d.mem (F (n+1) (4*B))=s.mem bucket ∧
    (∀b<B, d.mem (F (n+1) (4*b+2))= ~~~(0 : BitVec w)) ∧
    (∀a, a∉({0,2,4,12,14,18,30,r,q,F (n+1) (4*B)} : Finset ℕ) →
      (∀b<B,a≠F (n+1) (4*b+2)) → d.mem a=s.mem a) ∧
    ∀u ≤ x.size,(run P ω s u).pc=e+u

end DynBrooks


