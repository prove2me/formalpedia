-- Prove2me | Definitions.hex_9c.hex_a9.Def_DynBrooks_InstalledBankPageImage
-- name    : DynBrooks_InstalledBankPageImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:24:32.605627+00:00
-- url     : https://prove2.me/theorems/9ca99263-44cf-5a3c-9e71-01af7cbdcdf2
-- title:
--   Installed fresh-row allocation implements the entire updated directory and raw page image
-- statement:
--   The emitted word-RAM allocator preserves every original bank payload while creating the new empty row, giving exact odd-directory words, physical fields for all rows, source operands and program counters for the subsequent payload and tree repair.
-- source:
--   Fresh-row insertion branch of the sparse-bank word-RAM implementation. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_a9.hex_20.Def_DynBrooks_InstalledInsertEntry
import Definitions.hex_c1.hex_78.Def_DynBrooks_InstalledNewPage
import Definitions.hex_52.hex_2a.Def_DynBrooks_FreshBankLayout

namespace DynBrooks.PhysicalBankChanges

/-- State at the end of real fresh-row allocation. All odd directory entries
and all real rows have their complete exact updated interpretation, including
the empty payloads of the newly assigned bucket. Only finite working cells,
the new page count, row number, odd pointer, header, and local minima changed. -/
def InstalledBankPageImageSpec : Prop :=
  ∀ (R B b e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s pre : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let n := st.pages.length
    let L := st.pages++[q]
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let x := allocate R B
    b<B → q∉st.pages → bankFits (sharedBankGuard R B) w (n+1) →
    InsertPrepared R B b s pre cells st → pre.pc=e → PackedCodeAt P e (x.emit e) →
    let d := run P ω pre x.size
    d.mem 6=s.mem 6 ∧ d.mem 10=s.mem 10 ∧ d.mem (row R B)=BitVec.ofNat w (n+1) ∧
    d.mem 30=BitVec.ofNat w (n+1) ∧
    (∀ a, a%2=1 → (d.mem a).toNat=2*sharedBankStride B*pageNumber L a) ∧
    (∀ j, 0<j → ∀ f, f<sharedBankStride B → d.mem (F j f)=sharedLaneWord B L cells (freshLeafCache w n st.cache) j f) ∧
    BankPayloadView (sharedBankBase R B) B d cells ∧
    (∀a,a∉({0,2,4,12,14,18,30,row R B,q,F (n+1) (4*B)}:Finset ℕ) →
      (∀t<B,a≠F (n+1) (4*t+2)) → d.mem a=pre.mem a) ∧
    ∀u≤x.size,(run P ω pre u).pc=e+u

end DynBrooks.PhysicalBankChanges


