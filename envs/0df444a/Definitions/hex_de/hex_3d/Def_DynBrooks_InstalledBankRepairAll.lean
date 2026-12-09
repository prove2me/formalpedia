-- Prove2me | Definitions.hex_de.hex_3d.Def_DynBrooks_InstalledBankRepairAll
-- name    : DynBrooks_InstalledBankRepairAll
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:25:56.546917+00:00
-- url     : https://prove2.me/theorems/de3d78d6-1d19-573a-8a25-aff73c5f71ce
-- title:
--   Unrolled physical repair of all shared-bank ancestor caches
-- statement:
--   On an arbitrary transient packed layout, the whole bank-loop call appearing in insertion and swap-delete repairs the ancestor caches of all banks. Each bank incurs at most one logarithmic walk. The final memory frame covers untouched words even in the presence of overlaps among the banks’ tree paths.
-- source:
--   Correctness and cost of the statically unrolled ancestor loop following new-row allocation and compact deletion. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_c9.hex_1e.Def_DynBrooks_InstalledBankRepair

namespace DynBrooks

/-- All bank-specific repairs on a common row, as called by fresh insertion
and both repair stages of deletion. The cost is linear in the static body
plus only one logarithmic ancestor walk per bank. -/
def InstalledBankRepairAllSpec : Prop :=
  ∀ (R B src e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (n i : ℕ) (keys cache : ℕ → ℕ → ℕ),
    let f := fun j c => packedPageField (sharedBankBase R B) (sharedBankStride B) j c
    let x := PhysicalBankChanges.repairAll R B src
    2 ≤ w → i ≤ n → bankFits (sharedBankGuard R B) w n → s.pc=e → s.mem src=BitVec.ofNat w i →
    src∉installedRepairTemps → (∀ b<B, ∀ j∈tournamentPath i,src≠f j (sharedCacheField B b)) →
    PackedCodeAt P e (x.emit e) →
    (∀ b<B, ∀ j, 0<j → j ≤ n → keys b j<2^w ∧ cache b j<2^w ∧ s.mem (f j (4*b+2))=BitVec.ofNat w (keys b j)) →
    (∀ b<B, ∀ j, 0<j → s.mem (f j (sharedCacheField B b))=tournamentCacheWord w n (cache b) j) →
    ∃ t : ℕ, t ≤ x.size+B*(29*(tournamentPath i).length+2) ∧
      let d := run P ω s t
      d.pc=e+x.size ∧
      (∀ b<B, ∀ j, 0<j → d.mem (f j (sharedCacheField B b))=
        tournamentCacheWord w n (refreshTournament n (keys b) (cache b) i) j) ∧
      (∀ a, a∉installedRepairTemps → (∀ b<B, ∀ j∈tournamentPath i,a≠f j (sharedCacheField B b)) → d.mem a=s.mem a) ∧
      (∀ u<t, e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+x.size)

end DynBrooks


