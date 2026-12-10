-- Prove2me | Definitions.hex_17.hex_b8.Def_DynApproxIdx_Main_NativeSortAndInstallTerminal
-- name    : DynApproxIdx_Main_NativeSortAndInstallTerminal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:43:44.385456+00:00
-- url     : https://prove2.me/theorems/17b8dc4f-4011-512d-aaad-feb96b1ed004
-- title:
--   Sort terminal catalog references and install postings
-- statement:
--   The physical output pointer of the alternating lexical sort supplies the reference rows used by the terminal installer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_85.hex_84.Def_DynApproxIdx_Main_NativeBuildTerminalCatalog

namespace DynApproxIdx.Main.NativeSortAndInstallTerminal
open RangeTree.RAM NativeNumericFormation NativeMergeCatalog NativeCatalogSortPass NativePublishTerminalCatalog
open RangeTree.RAM.Expr (reg)

structure Parameters where
  arena : ℕ
  bank : ℕ
  destination : ℕ
  origin : ℕ
  side : ℕ
  domain : ℕ

def Parameters.header (a : Parameters) (n : ℕ) := [a.bank,a.destination,a.arena,a.origin,a.side,n]
def fields : List (ℕ×ℕ) := [(38,13),(37,18),(40,19),(59,20),(49,21),(36,22),(39,23)]
def loads : List (ℕ×ℕ) → Cmd
  | [] => .skip
  | (r,i)::rest => .seq (.set r (NativeRopePrefix.value i)) (loads rest)
def prepare := loads fields
def program (cmp : Cmd) := Cmd.seq (NativeSortCatalog.program cmp) (.seq prepare NativeBuildTerminalCatalog.program)

def Table (m : Model) (a : Parameters) (n : ℕ) (s : NatState) := wordsAt s.mem (m.g+18) (a.header n)
def Decoded (a : Parameters) (p n : ℕ) (s : NatState) :=
  s.mem 38=p ∧ s.mem 37=a.bank ∧ s.mem 40=a.destination ∧ s.mem 59=a.arena ∧ s.mem 49=a.origin ∧ s.mem 36=a.side ∧ s.mem 39=n

def Kept (m : Model) (src dst n : ℕ) := ∀j,m.g+18 ≤ j → j < m.g+24 →
  m.held j ∧ outside src n j ∧ outside dst n j

def Spec := (∀ (back : Bool) (σ src dst : ℕ) (m : Model) (a : Parameters) (xs : List ℕ) (decode : ℕ→Entry) (s : NatState),
    m.R=cap σ → Stable m → Oracle m → Fit m src dst xs.length → 2*(xs.length+1) < m.R → m.g+24 < m.R →
    NativeSortCatalog.Ready m src dst xs.length s → wordsAt s.mem src xs → (∀i∈xs,i < m.R) →
    Table m a xs.length s → (∀v∈fields,m.writable v.1) → (∀v∈a.header xs.length,v < m.R) → Kept m src dst xs.length →
    (∀p∈xs,(decode p).key.descriptor=p ∧ (decode p).key.text back=m.key p) →
    (∀ (base : ℕ) (out : List ℕ) (u : NatState),out.Perm xs → (base=src ∨ base=dst) → m.valid u →
      Decoded a base xs.length u → wordsAt u.mem base out →
      NativeBuildTerminalCatalog.Ready back σ a.arena a.bank a.origin a.side a.domain base a.destination (out.map decode) u) →
    ∃ (cost : ℕ) (d : NatState) (out : List ℕ),
      cost ≤ 15+14*xs.length+NativeSortCatalog.Rate m xs.length*Nat.clog 2 (max 1 xs.length) ∧
      BEval (cap σ) (program m.compare) s cost d ∧ out.Perm xs ∧
      (out.map (fun p=>(decode p).key.text back)).Pairwise (· ≤ ·) ∧
      NativeCatalogLookup.rowsAt a.destination ((out.map decode).map Entry.row) d.mem ∧
      AnchorTerminalPostings.prefixLists a.arena a.origin a.side a.domain d (fun i=>IndexedErrata.positions i 0 (NativeBuildTerminalCatalog.abstractEntries back (out.map decode))) ∧
      d.input=s.input ∧ d.output=s.output) ∧ (∀cmp,cmp.room → (program cmp).room)
end DynApproxIdx.Main.NativeSortAndInstallTerminal


