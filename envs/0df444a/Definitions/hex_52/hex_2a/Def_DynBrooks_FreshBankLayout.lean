-- Prove2me | Definitions.hex_52.hex_2a.Def_DynBrooks_FreshBankLayout
-- name    : DynBrooks_FreshBankLayout
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:22:36.860774+00:00
-- url     : https://prove2.me/theorems/522a81f4-c7f5-5878-bf25-45202546aa4c
-- title:
--   Exact raw layout when a write activates a fresh shared bank page
-- statement:
--   Allocating a fresh physical row, then storing the first nonzero key, and repairing all its ancestors agrees word by word with the planned packed-bank layout. The physically zero subtree caches in the new leaf are correctly interpreted as the largest unsigned key before the first repair.
-- source:
--   Physical fresh-insertion path of the sparse word-RAM bank compiler. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_4a.hex_03.Def_DynBrooks_StableBankImage

namespace DynBrooks

/-- An empty subtree in the newly active leaf has a physically zero cache
word. Normalize its logical cache to the largest key until its first repair. -/
def freshLeafCache (w n : ℕ) (cache : ℕ → ℕ → ℕ) (b : ℕ) : ℕ → ℕ :=
  Function.update (cache b) (n+1) (2^w-1)

def allocatedBankField {w} (B q n j f : ℕ) (initial : BitVec w) : BitVec w :=
  if j=n+1 ∧ f=4*B then BitVec.ofNat w q else
  if j=n+1 ∧ f<4*B ∧ f%4=2 then ~~~(0 : BitVec w) else initial

/-- The three physical stages of fresh insertion have the right common-row
image. Allocation creates an empty extra row with normalized zero caches.
The update writes two raw fields of the extra row. Repairing the new leaf and
its ancestors in every bank is exactly the planned append-cache update. -/
def FreshBankLayoutSpec : Prop :=
  (∀ (w B b k : ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w), b<B → LiveDirectoryPages cells pages → directorySlot k∉pages →
    let q := directorySlot k
    let n := pages.length
    let L := pages++[q]
    let old := freshLeafCache w n cache
    let after := cells.update (b,k) v
    (∀j f, f<sharedBankStride B → sharedLaneWord B L cells old j f=
      allocatedBankField B q n j f (sharedLaneWord B pages cells cache j f)) ∧
    (∀j f, f<sharedBankStride B → sharedLaneWord B L after old j f=
      if j=n+1 ∧ f=4*b+k%2 then v else if j=n+1 ∧ f=4*b+2 then BitVec.ofNat w (bankPageMinimum after b q)
      else sharedLaneWord B L cells old j f) ∧
    (bankPageOccupied B after q=true → ∀a,
      refreshTournament (n+1) (sharedRowKeys after L a) (old a) (n+1)=afterBankCache B cells pages cache b k v a)) ∧
  ∀ (w B : ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (L : List ℕ) (old newCache : ℕ → ℕ → ℕ)
    (j f : ℕ), f<sharedBankStride B →
    sharedLaneWord B L cells newCache j f=
      if 0<j ∧ 4*B<f then tournamentCacheWord w L.length (newCache (f-(4*B+1))) j
      else sharedLaneWord B L cells old j f

end DynBrooks


