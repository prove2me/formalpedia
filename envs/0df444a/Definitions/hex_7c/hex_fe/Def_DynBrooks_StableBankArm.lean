-- Prove2me | Definitions.hex_7c.hex_fe.Def_DynBrooks_StableBankArm
-- name    : DynBrooks_StableBankArm
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:35:06.093698+00:00
-- url     : https://prove2.me/theorems/7cfe69c1-5f59-56a9-a063-589b4c747235
-- title:
--   The complete native existing-page insertion arm updates every bank word correctly
-- statement:
--   The concrete payload/minimum store and native ancestor loop, composed exactly as in the insertion bytecode, produce the full required image of every positive arena row. The theorem covers arbitrary transient metadata, preserves all off-path words, proves containment of every PC, and bounds the complete running time by the static body plus one ancestor walk.
-- source:
--   The contiguous existing-bucket arm of the fixed bank insertion program. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_4a.hex_03.Def_DynBrooks_StableBankImage
import Definitions.hex_80.hex_4b.Def_DynBrooks_InstalledBankPayload
import Definitions.hex_c9.hex_1e.Def_DynBrooks_InstalledBankRepair

namespace DynBrooks

/-- The nonempty-page insertion arm is exactly a payload/minimum store
followed by one physical cache repair. This contract checks its effects on
every data row and the complete frame for the surrounding directory, source
registers, counts and transient metadata. -/
def StableBankArmSpec : Prop :=
  ∀ (R B b e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (initial : ℕ → BitVec w) (st : SharedBankStorage R B w cells initial),
    let f := fun j c => packedPageField (sharedBankBase R B) (sharedBankStride B) j c
    let x := (PhysicalBankChanges.payloadUpdate R B b).seq (PhysicalBankChanges.repair R B b (PhysicalBankChanges.row R B))
    let k := (s.mem 6).toNat
    let v := s.mem 10
    let q := directorySlot k
    let i := st.pages.idxOf q+1
    let after := cells.update (b,k) v
    let updated := refreshTournament st.pages.length (sharedRowKeys after st.pages b) (st.cache b) i
    2 ≤ w → b<B → s.pc=e → PackedCodeAt P e (x.emit e) → q∈st.pages → bankPageOccupied B after q=true →
    s.mem (PhysicalBankChanges.row R B)=BitVec.ofNat w i → BankPayloadView (sharedBankBase R B) B s cells →
    (∀ a, a%2=1 → s.mem a=initial a) →
    (∀ j, 0<j → ∀ g, g<sharedBankStride B → s.mem (f j g)=initial (f j g)) →
    ∃ t : ℕ, t ≤ x.size+29*(tournamentPath i).length+2 ∧
      let d := run P ω s t
      d.pc=e+x.size ∧
      (∀ j, 0<j → ∀ g, g<sharedBankStride B →
        d.mem (f j g)=stableBankField B b k st.pages after v updated j g (initial (f j g))) ∧
      (∀ a, a∉installedRepairTemps → a≠f i (4*b+k%2) → a≠f i (4*b+2) →
        (∀ j∈tournamentPath i,a≠f j (sharedCacheField B b)) → d.mem a=s.mem a) ∧
      ∀ u<t, e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+x.size

end DynBrooks


