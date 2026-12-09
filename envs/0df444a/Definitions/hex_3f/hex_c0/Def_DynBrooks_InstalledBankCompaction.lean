-- Prove2me | Definitions.hex_3f.hex_c0.Def_DynBrooks_InstalledBankCompaction
-- name    : DynBrooks_InstalledBankCompaction
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:23:15.406546+00:00
-- url     : https://prove2.me/theorems/3fc0bb29-fca0-547c-a205-5472772122ec
-- title:
--   Native packing and relocation of the last occupied page into a retired row
-- statement:
--   The installed compaction code relocates the last physical page into the vacancy, adjusts the odd directory entries, and clears the old last page. Every raw payload, minimum and header field follows the relocated page order, and all cached minima retain their physical positions. The specification covers the case where the source and destination coincide.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Appendix A, packed physical memory for the phase replay compiler. Deletion companion to the existing shared-bank write plan and page reclamation results.

import Definitions.hex_ea.hex_5f.Def_DynBrooks_NativeWordActions
namespace DynBrooks
/-- Moving a last bank page changes the two odd directory words and the page-owned
fields only. Cached subtree minima stay at their physical tree positions. -/
def InstalledBankCompactionSpec : Prop :=
  ∀ (R B e w n i : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let moved := (s.mem (F n (4*B))).toNat
    let retired := (s.mem (PhysicalBankChanges.bucket R B)).toNat
    let x := PhysicalBankChanges.compact R B
    0<B → 0< i → i≤n → bankFits (sharedBankGuard R B) w n → s.pc=e → PackedCodeAt P e (x.emit e) →
    s.mem (PhysicalBankChanges.last R B)=BitVec.ofNat w n →
    s.mem (PhysicalBankChanges.row R B)=BitVec.ofNat w i → moved%2=1 → retired%2=1 →
    let d := run P ω s x.size
    (∀ a, a%2=1 → d.mem a =
      if a=retired then 0 else if a=moved then BitVec.ofNat w (2*sharedBankStride B*i) else s.mem a) ∧
    (∀ j f, f<sharedBankStride B → d.mem (F j f) =
      if f≤4*B then if j=n then 0 else if j=i then s.mem (F n f) else s.mem (F j f) else s.mem (F j f)) ∧
    (∀ a, 28 ≤ a → a%2=0 → (∀ j, 0<j → ∀ f, f≤4*B → a≠F j f) → d.mem a=s.mem a) ∧
    ∀ u ≤ x.size,(run P ω s u).pc=e+u
end DynBrooks


