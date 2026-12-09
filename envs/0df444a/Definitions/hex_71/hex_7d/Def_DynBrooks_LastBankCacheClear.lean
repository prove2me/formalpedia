-- Prove2me | Definitions.hex_71.hex_7d.Def_DynBrooks_LastBankCacheClear
-- name    : DynBrooks_LastBankCacheClear
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:23:34.237958+00:00
-- url     : https://prove2.me/theorems/717da3a5-75fb-5461-96ce-b80c8e4831d4
-- title:
--   Physical clearing contract for the old last row of the dense page tournament
-- statement:
--   Immediately after the active tournament length decreases, a static loop over the banks clears exactly the previous last cache of each bank. Every other data word and the entire protected register interval are preserved. Each internal program counter is the entry address plus the elapsed number of instructions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Appendix A, packed physical memory for the phase replay compiler. Deletion companion to the existing shared-bank write plan and page reclamation results.

import Definitions.hex_ea.hex_5f.Def_DynBrooks_NativeWordActions
namespace DynBrooks
/-- The selected last row is cleared in every bank before shrinking the tournament. -/
def LastBankCacheClearSpec : Prop :=
  ∀ (R B e w n : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let x := PhysicalBankChanges.clearLastCaches R B
    0<B → s.pc=e → PackedCodeAt P e (x.emit e) →
    s.mem (PhysicalBankChanges.last R B)=BitVec.ofNat w n →
    bankFits (sharedBankGuard R B) w n →
    let d := run P ω s x.size
    (∀ b<B, d.mem (F n (sharedCacheField B b))=0) ∧
    (∀ a, a∉({0,2,4,12,14,18} : Finset ℕ) → (∀ b<B,a≠F n (sharedCacheField B b)) → d.mem a=s.mem a) ∧
    ∀ u ≤ x.size,(run P ω s u).pc=e+u
end DynBrooks


