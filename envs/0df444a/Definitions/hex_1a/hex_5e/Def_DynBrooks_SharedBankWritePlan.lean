-- Prove2me | Definitions.hex_1a.hex_5e.Def_DynBrooks_SharedBankWritePlan
-- name    : DynBrooks_SharedBankWritePlan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:42:03.869538+00:00
-- url     : https://prove2.me/theorems/1a5ebb90-c16e-54ad-8883-826258b31a61
-- title:
--   Exact population, page and tournament transition of a sparse-bank word update
-- statement:
--   A finite-support bank write determines all global and per-bank population changes, whether its shared bucket is occupied, the compact page order by append or swap-delete, and the per-bank ancestor cache updates. Output includes a constructor for the full storage invariant from the resulting raw physical words.
-- source:
--   Original joint compact-page occupancy and tournament transition for the sparse-bank compiler. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_4b.hex_30.Def_DynBrooks_SharedBankStorage

namespace DynBrooks

/-- Occupancy is tested on both payloads in each named bank, including when a
live key equals the largest word used as a local-minimum sentinel. -/
def bankPageOccupied {w} (B : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (bucket : ℕ) : Bool :=
  (List.range B).any fun b => decide (cells (b,2*(bucket/2))≠0 ∨ cells (b,2*(bucket/2)+1)≠0)

/-- A raw-word update retains the existing compact order, appends the first
occupant's bucket, or moves the last bucket into the retired bucket's old row. -/
noncomputable def afterBankPages {w} (B : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ)
    (target key : ℕ) (v : BitVec w) : List ℕ :=
  let q := directorySlot key
  let occupied := bankPageOccupied B (cells.update (target,key) v) q
  if q∈pages then
    if occupied then pages else compactPageOrder pages (pages.idxOf q) ((pages[pages.length-1]?).getD 0)
  else if occupied then pages++[q] else pages

/-- Bottom-up updates use the existing shared row coordinates. Local cell
replacement runs before retirement. The former last parent is repaired before
the replacement row on swap-delete. -/
noncomputable def afterBankCache {w} (B : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (target key : ℕ) (v : BitVec w) (bank : ℕ) : ℕ → ℕ :=
  let q := directorySlot key
  let cells' := cells.update (target,key) v
  let occupied := bankPageOccupied B cells' q
  let n := pages.length
  let keys := sharedRowKeys cells' pages bank
  if q∈pages then
    let i := pages.idxOf q+1
    let localEdit := if bank=target then refreshTournament n keys (cache bank) i else cache bank
    if occupied then localEdit else erasedCache n keys localEdit i
  else if occupied then insertedCache n keys (cache bank) (bankPageMinimum cells' bank q) else cache bank

def bankPopulation {w} (cells : (ℕ × ℕ) →₀ BitVec w) (b : ℕ) : ℕ :=
  ((cells.support.filter (fun a => a.1=b)).image Prod.snd).card

/-- The guarded logical update fixes both physical populations and the entire
post-write page and tournament layout. Any word memory realizing these fields
satisfies the full shared-bank invariant, independently of intermediate raw
writes, ancestor-path overlaps and whether the final page moved into itself. -/
def SharedBankWritePlanSpec : Prop :=
  ∀ (R B w : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (m : ℕ → BitVec w) (st : SharedBankStorage R B w cells m)
    (b k : ℕ) (v : BitVec w), b<B → k<2^w → 0<w →
  let newCells := cells.update (b,k) v
  let pages := afterBankPages B cells st.pages b k v
  let cache := afterBankCache B cells st.pages st.cache b k v
  let δ (z : ℕ) := if cells (b,k)=0 then if v=0 then z else z+1 else if v=0 then z-1 else z
  newCells.support.card=δ cells.support.card ∧
  (∀ a, bankPopulation newCells a=if a=b then δ (bankPopulation cells a) else bankPopulation cells a) ∧
  (bankPageOccupied B newCells (directorySlot k)=true ↔ directorySlot k∈newCells.support.image (fun a => directorySlot a.2)) ∧
  LiveDirectoryPages newCells pages ∧
  (∀ a<B, TournamentValid pages.length (sharedRowKeys newCells pages a) (cache a)) ∧
  (∀ a<B, ∀ j, 0<j → j≤pages.length → sharedRowKeys newCells pages a j<2^w ∧ cache a j<2^w) ∧
  ∀ m' : ℕ → BitVec w, bankFits (sharedBankGuard R B) w newCells.support.card →
    m' 28=BitVec.ofNat w newCells.support.card → m' 30=BitVec.ofNat w pages.length →
    (∀ a<B, m' (packedCountReg R a)=BitVec.ofNat w (bankPopulation newCells a)) →
    (∀ a, a%2=1 → (m' a).toNat=2*sharedBankStride B*pageNumber pages a) →
    (∀ row f, f<sharedBankStride B → m' (packedPageField (sharedBankBase R B) (sharedBankStride B) row f)=
      sharedLaneWord B pages newCells cache row f) →
    ∃ h : SharedBankStorage R B w newCells m', h.pages=pages ∧ h.cache=cache

end DynBrooks


