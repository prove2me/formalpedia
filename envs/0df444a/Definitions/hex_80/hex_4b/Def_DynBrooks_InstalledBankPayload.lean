-- Prove2me | Definitions.hex_80.hex_4b.Def_DynBrooks_InstalledBankPayload
-- name    : DynBrooks_InstalledBankPayload
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:20:46.269136+00:00
-- url     : https://prove2.me/theorems/804bd2ae-6d09-52a1-b25c-74acb5f6d2d1
-- title:
--   The installed payload update writes the chosen word and raw minimum and preserves all banks
-- statement:
--   For arbitrary word width and any transient packed directory containing the chosen bucket, the emitted literal, payload store and minimum recomputation make exactly the two specified data writes and preserve the interpretation of every bank at every key. The caller needs no preloaded lane register.
-- source:
--   Direct verification of the full payload-and-minimum call shared by the emitted insertion and deletion routines. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges

namespace DynBrooks

/-- On any transient compact directory with a physical row for the target
bucket, the linked payload-and-local-minimum routine writes exactly its pair
of data words and preserves the whole-bank interpretation. -/
def InstalledBankPayloadSpec : Prop :=
  ∀ (R B b : ℕ), b<B → ∀ (P : Program) (e w : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ),
    let base := sharedBankBase R B
    let stride := sharedBankStride B
    let x := PhysicalBankChanges.payloadUpdate R B b
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let r := pageNumber pages q
    let a := packedPageField base stride r (4*b+k%2)
    let m := packedPageField base stride r (4*b+2)
    let after := cells.update (b,k) (s.mem 10)
    0<w → s.pc=e → PackedCodeAt P e (x.emit e) → BankPayloadView base B s cells →
    (∀ k, (s.mem (directorySlot k)).toNat=2*stride*pageNumber pages (directorySlot k)) →
    q∈pages → bankFits (sharedBankGuard R B) w pages.length →
    let d := run P ω s x.size
    BankPayloadView base B d after ∧ d.mem a=s.mem 10 ∧ d.mem m=BitVec.ofNat w (bankPageMinimum after b q) ∧
    (forall x, x≠0 → x≠2 → x≠4 → x≠8 → x≠12 → x≠14 → x≠a → x≠m → d.mem x=s.mem x) ∧
    (∀ u≤x.size, (run P ω s u).pc=e+u)

end DynBrooks


