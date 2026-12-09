-- Prove2me | Definitions.hex_c9.hex_1e.Def_DynBrooks_InstalledBankRepair
-- name    : DynBrooks_InstalledBankRepair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:16:16.514408+00:00
-- url     : https://prove2.me/theorems/c91e0a8b-3f23-5c9e-89c9-57d550f02383
-- title:
--   Physical ordinary-RAM repair call in a selected packed bank
-- statement:
--   The actual bank-parameterized instruction block materializes its constants, copies the selected index before it changes the scratch registers, and updates exactly the chosen ancestor caches. It applies to transient arbitrary-width heaps during insertion, deletion and relocation, including an empty path.
-- source:
--   Direct verification of the full bank-specific repair call in the emitted insertion and deletion routines. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges

namespace DynBrooks

/-- All even temporary registers in the actual static wrapper. Its field
parameterization preserves the source registers, every directory word, all
page metadata, and the caches of every other bank. -/
def installedRepairTemps : Finset ℕ := {0,2,4,6,8,10,12,14,16,18,20,22,24,26}

/-- The installed bank-specific repair accepts an arbitrary transient page
view. Its only mutations outside working registers are the cache cells on
the ancestor path. Every intermediate instruction lies inside this block. -/
def InstalledBankRepairSpec : Prop :=
  ∀ (R B b src : ℕ), b<B → ∀ (P : Program) (e w : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (n i : ℕ) (keys cache : ℕ → ℕ),
    let f := fun j c => packedPageField (sharedBankBase R B) (sharedBankStride B) j c
    let x := PhysicalBankChanges.repair R B b src
    let t := x.size-29+29*(tournamentPath i).length+2
    2≤w → i≤n → bankFits (sharedBankGuard R B) w n → s.pc=e → s.mem src=BitVec.ofNat w i →
    PackedCodeAt P e (x.emit e) →
    (∀ j, 0<j → j≤n → keys j<2^w ∧ cache j<2^w ∧ s.mem (f j (4*b+2))=BitVec.ofNat w (keys j)) →
    (∀ j, 0<j → s.mem (f j (sharedCacheField B b))=tournamentCacheWord w n cache j) →
    let d := run P ω s t
    d.pc=e+x.size ∧
    (∀ j, 0<j → d.mem (f j (sharedCacheField B b))=tournamentCacheWord w n (refreshTournament n keys cache i) j) ∧
    (∀ a, a∉installedRepairTemps → (∀ j∈tournamentPath i, a≠f j (sharedCacheField B b)) → d.mem a=s.mem a) ∧
    (∀ u<t, e≤(run P ω s u).pc ∧ (run P ω s u).pc<e+x.size)

end DynBrooks


