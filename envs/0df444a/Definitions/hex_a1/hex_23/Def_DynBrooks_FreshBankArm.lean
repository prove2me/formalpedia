-- Prove2me | Definitions.hex_a1.hex_23.Def_DynBrooks_FreshBankArm
-- name    : DynBrooks_FreshBankArm
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:25:17.493536+00:00
-- url     : https://prove2.me/theorems/a123bc00-9b6d-5cc5-a409-63ef992f8f0f
-- title:
--   The complete native first-occupant insertion arm realizes the updated bank layout
-- statement:
--   From its entry label to its exit, the fixed word-RAM branch allocates an absent odd bucket, updates the actual payload and local minimum, and repairs all banks along the new leaf path, preserving every unrelated physical field and staying within the logarithmic time allowance.
-- source:
--   Fresh-bucket arm of the native shared-bank word-RAM insertion. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_9c.hex_a9.Def_DynBrooks_InstalledBankPageImage
import Definitions.hex_80.hex_4b.Def_DynBrooks_InstalledBankPayload
import Definitions.hex_de.hex_3d.Def_DynBrooks_InstalledBankRepairAll

namespace DynBrooks.PhysicalBankChanges

/-- The complete installed new-bucket arm, from allocation through the final
cache repair, establishes every non-sentinel row, odd directory word and
page count of the planned updated representation. Its frame covers protected
registers and untouched sentinel lanes. -/
def FreshBankArmSpec : Prop :=
  ∀ (R B b e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s pre : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let n := st.pages.length+1
    let L := st.pages++[q]
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let newCells := cells.update (b,k) (s.mem 10)
    let newCache := afterBankCache B cells st.pages st.cache b k (s.mem 10)
    let x := newArm R B b
    2≤w → b<B → q∉st.pages → bankPageOccupied B newCells q=true → bankFits (sharedBankGuard R B) w n →
    InsertPrepared R B b s pre cells st → pre.pc=e → PackedCodeAt P e (x.emit e) →
    ∃ t : ℕ, t≤x.size+B*(29*(tournamentPath n).length+2) ∧
      let d := run P ω pre t
      d.pc=e+x.size ∧ d.mem 30=BitVec.ofNat w n ∧
      (∀ a, a%2=1 → (d.mem a).toNat=2*sharedBankStride B*pageNumber L a) ∧
      (∀ j, 0<j → ∀ f, f<sharedBankStride B → d.mem (F j f)=sharedLaneWord B L newCells newCache j f) ∧
      (∀ a, 28≤a → a%2=0 → a≠30 → a≠row R B → (∀j,0<j → ∀f,f<sharedBankStride B → a≠F j f) →
        d.mem a=pre.mem a) ∧
      ∀u<t,e≤(run P ω pre u).pc ∧ (run P ω pre u).pc<e+x.size

end DynBrooks.PhysicalBankChanges


