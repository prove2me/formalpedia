-- Prove2me | Definitions.hex_83.hex_f4.Def_DynBrooks_RetiringBankLayout
-- name    : DynBrooks_RetiringBankLayout
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:22:25.919881+00:00
-- url     : https://prove2.me/theorems/83f44fd0-41db-5739-a8b4-ecfa065c788f
-- title:
--   Physical layouts between the stages of swap deletion in a shared bank arena
-- statement:
--   When the last occupied word of a shared page is removed, deleting the last cache row, repairing its parent, relocating the last remaining page into the vacancy, and repairing the destination produce the exact raw words and logical caches prescribed by the write plan. The result covers the final-page and single-page cases as well as an interior vacancy.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Appendix A, packed physical memory for the phase replay compiler. Deletion companion to the existing shared-bank write plan and page reclamation results.

import Definitions.hex_4a.hex_03.Def_DynBrooks_StableBankImage
namespace DynBrooks
/-- Before moving the page, its payload and header still occupy the last row
while the tournament caches already use the shortened length. -/
def retiringBankField {w} (B : ℕ) (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w)
    (cache : ℕ → ℕ → ℕ) (j f : ℕ) : BitVec w :=
  if 0<j ∧ 4*B<f then tournamentCacheWord w (pages.length-1) (cache (f-(4*B+1))) j
  else sharedLaneWord B pages cells cache j f

def retireLocalCache {w} (pages : List ℕ) (after : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (target row a : ℕ) :=
  if a=target then refreshTournament pages.length (sharedRowKeys after pages a) (cache a) row else cache a

def retireParentCache {w} (pages : List ℕ) (after : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (target row a : ℕ) :=
  refreshTournament (pages.length-1) (sharedRowKeys after pages a) (retireLocalCache pages after cache target row a) (pages.length/2)

/-- The four retirement stages coincide with the prescribed page order and all-bank
cache functions. The retired index is one-based in the arena. -/
def RetiringBankLayoutSpec : Prop :=
  (∀ (w B b k : ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w), directorySlot k∈pages → bankPageOccupied B (cells.update (b,k) v) (directorySlot k)=false →
    let n := pages.length
    let i := pages.idxOf (directorySlot k)+1
    let after := cells.update (b,k) v
    let L := afterBankPages B cells pages b k v
    let localEdit := retireLocalCache pages after cache b i
    let parentEdit := retireParentCache pages after cache b i
    L.length=n-1 ∧
    (∀j f, f<sharedBankStride B → retiringBankField B pages after localEdit j f=
      if j=n ∧ 4*B<f then 0 else sharedLaneWord B pages after localEdit j f) ∧
    (∀j f, f<sharedBankStride B → retiringBankField B pages after parentEdit j f=
      if 0<j ∧ 4*B<f then tournamentCacheWord w (n-1) (parentEdit (f-(4*B+1))) j
      else retiringBankField B pages after localEdit j f) ∧
    (∀j f, f<sharedBankStride B → sharedLaneWord B L after parentEdit j f=
      if f≤4*B then
        if j=n then 0 else if j=i then retiringBankField B pages after parentEdit n f else retiringBankField B pages after parentEdit j f
      else retiringBankField B pages after parentEdit j f) ∧
    (∀ a, afterBankCache B cells pages cache b k v a =
      if i<n then refreshTournament (n-1) (sharedRowKeys after L a) (parentEdit a) i else parentEdit a)) ∧
  ∀ (w B : ℕ) (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
      (j f : ℕ), f<sharedBankStride B → 0<j → j≤pages.length-1 →
      retiringBankField B pages cells cache j f=sharedLaneWord B pages cells cache j f
end DynBrooks


