-- Prove2me | Definitions.hex_27.hex_8d.Def_DynBrooks_SharedPageTournaments
-- name    : DynBrooks_SharedPageTournaments
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:55:37.360955+00:00
-- url     : https://prove2.me/theorems/278d1a0a-6eec-5da9-904a-e03b713d0250
-- title:
--   Minimum tournaments sharing the physical page order across banks
-- statement:
--   Every packed page covers two consecutive full-width keys in every bank. Define its representative for a bank as its smaller occupied key or the largest unsigned word when locally empty. Use the same physical page row positions in all binary minimum tournaments. The statements identify the root with the exact least occupied key and describe the ancestor repairs under writing, appending, and compact reclamation. These definitions support a dictionary with no separate per-bank row permutation or reverse-position array.
-- source:
--   Original shared-page-order index for physical sparse-bank compilation. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_75.hex_85.Def_DynBrooks_PackedPageReclamation
import Definitions.hex_84.hex_54.Def_DynBrooks_PackedTournament

namespace DynBrooks

/-- Two consecutive full-width keys share an odd directory page. If both payloads
of one bank are zero, use the largest unsigned word as its local minimum. -/
def bankPageMinimum {w : ℕ} (cells : (ℕ × ℕ) →₀ BitVec w) (bank bucket : ℕ) : ℕ :=
  let even := 2*(bucket/2)
  if cells (bank,even) ≠ 0 then even else if cells (bank,even+1) ≠ 0 then even+1 else 2^w-1

/-- All banks share the same implicit-tree row indices, namely the page numbers
already obtained from the directory. Raw per-bank keys move with each page.
Per-bank cached minima stay in the positions of the implicit tree. -/
def sharedRowKeys {w : ℕ} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (bank i : ℕ) : ℕ :=
  if i=0 then 2^w-1 else
    match pages[i-1]? with
    | none => 2^w-1
    | some bucket => bankPageMinimum cells bank bucket

/-- The nonempty bank root is its exact smallest occupied full-width key, including
the maximum possible key. Cell replacement repairs only the affected bank and
one ancestor path. Page insertion or swap-delete reuses the same physical order
for every bank, even when several empty local minima equal the maximum word. -/
def SharedPageTournamentSpec : Prop :=
  (∀ (w : ℕ) (c : BankConfig w) (pages : List ℕ), LiveDirectoryPages c.cells pages →
    (∀ a∈c.cells.support, a.2<2^w) → ∀ (b : ℕ) (cache : ℕ → ℕ),
    TournamentValid pages.length (sharedRowKeys c.cells pages b) cache →
    ∀ h : (bankKeys c b).Nonempty, cache 1=(bankKeys c b).min' h) ∧
  (∀ (w : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ)
    (target key r bank : ℕ) (v : BitVec w) (cache : ℕ → ℕ),
    pages.Nodup → (∀ q∈pages, q%2=1) → pages[r]?=some (directorySlot key) →
    TournamentValid pages.length (sharedRowKeys cells pages bank) cache →
    let keys := sharedRowKeys (cells.update (target,key) v) pages bank
    TournamentValid pages.length keys
      (if bank=target then refreshTournament pages.length keys cache (r+1) else cache)) ∧
  (∀ (w : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (b bucket : ℕ) (cache : ℕ → ℕ),
    TournamentValid pages.length (sharedRowKeys cells pages b) cache →
    TournamentValid (pages.length+1) (sharedRowKeys cells (pages++[bucket]) b)
      (insertedCache pages.length (sharedRowKeys cells pages b) cache (bankPageMinimum cells b bucket))) ∧
  ∀ (w : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (r moved b : ℕ) (cache : ℕ → ℕ),
    r<pages.length → pages[pages.length-1]?=some moved →
    TournamentValid pages.length (sharedRowKeys cells pages b) cache →
    TournamentValid (pages.length-1) (sharedRowKeys cells (compactPageOrder pages r moved) b)
      (erasedCache pages.length (sharedRowKeys cells pages b) cache (r+1))

end DynBrooks


