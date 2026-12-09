-- Prove2me | Definitions.hex_4a.hex_03.Def_DynBrooks_StableBankImage
-- name    : DynBrooks_StableBankImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:29:20.904067+00:00
-- url     : https://prove2.me/theorems/4a037095-0f9a-5829-b39b-19275c956e38
-- title:
--   A stable-page bank write reconstructs the complete arena from its two data changes and ancestor caches
-- statement:
--   For every width and in-range field, changing a key in an existing bucket modifies its one payload lane, its one unsigned-minimum lane and the selected bank’s replacement cache. All unrelated data, header, sentinel and cache words are unchanged. If the bucket remains live, these exact physical word effects together with the counters and directory reconstruct the entire sparse-bank storage invariant.
-- source:
--   Concrete end-state calculation for the existing-page insertion and surviving-page erasure code paths. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_1a.hex_5e.Def_DynBrooks_SharedBankWritePlan

namespace DynBrooks

/-- The state of one original field after changing a key in an existing row
and replacing at most the selected bank's caches. For empty and sentinel rows
the cache word convention is the same as the physical repair block's. -/
def stableBankField {w} (B b k : ℕ) (pages : List ℕ) (after : (ℕ×ℕ) →₀ BitVec w) (v : BitVec w)
    (newCache : ℕ → ℕ) (j f : ℕ) (old : BitVec w) : BitVec w :=
  let q := directorySlot k
  let i := pages.idxOf q + 1
  if j=i ∧ f=4*b+k%2 then v else
  if j=i ∧ f=4*b+2 then BitVec.ofNat w (bankPageMinimum after b q) else
  if 0<j ∧ f=sharedCacheField B b then tournamentCacheWord w pages.length newCache j else old

/-- Both the transient payload/local-minimum image with the old caches and the
final image after an ancestor repair are covered by the same field formula.
When the bucket stays occupied, the physical counts, directory and these
explicit word effects suffice to reconstruct the entire sparse-bank state. -/
def StableBankImageSpec : Prop :=
  (∀ (w B b k : ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w) (newCache : ℕ → ℕ), b<B → LiveDirectoryPages cells pages → directorySlot k∈pages →
    ∀ j f, f<sharedBankStride B →
      sharedLaneWord B pages (cells.update (b,k) v) (Function.update cache b newCache) j f =
      stableBankField B b k pages (cells.update (b,k) v) v newCache j f (sharedLaneWord B pages cells cache j f)) ∧
  ∀ (R B w : ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (m : ℕ → BitVec w) (st : SharedBankStorage R B w cells m)
    (b k : ℕ) (v : BitVec w) (m' : ℕ → BitVec w),
    let after := cells.update (b,k) v
    let q := directorySlot k
    let i := st.pages.idxOf q+1
    let cache := refreshTournament st.pages.length (sharedRowKeys after st.pages b) (st.cache b) i
    let a := fun j f => packedPageField (sharedBankBase R B) (sharedBankStride B) j f
    0<w → b<B → k<2^w → q∈st.pages → bankPageOccupied B after q=true →
    bankFits (sharedBankGuard R B) w after.support.card →
    m' 28=BitVec.ofNat w after.support.card → m' 30=m 30 →
    (∀ i<B, m' (packedCountReg R i)=BitVec.ofNat w (bankPopulation after i)) →
    (∀ p,p%2=1 → m' p=m p) →
    (∀ j f, f<sharedBankStride B → m' (a j f)=stableBankField B b k st.pages after v cache j f (m (a j f))) →
    Nonempty (SharedBankStorage R B w after m')

end DynBrooks


