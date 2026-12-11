-- Prove2me | Definitions.hex_c6.hex_5e.Def_DynApproxIdx_Main_NativeStableTerminalInstall
-- name    : DynApproxIdx_Main_NativeStableTerminalInstall
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:34:16.04623+00:00
-- url     : https://prove2.me/theorems/c65e441b-0a7d-57c3-9d7b-1161dd2437c7
-- title:
--   Install terminal catalog rows in exact stable abstract order
-- statement:
--   The installed rows and owner postings agree with the pure stable sort even for equal keys, preserving all disjoint heap regions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_17.hex_b8.Def_DynApproxIdx_Main_NativeSortAndInstallTerminal
import Definitions.hex_87.hex_2a.Def_DynApproxIdx_Main_NativeStableCatalogSort

namespace DynApproxIdx.Main.NativeStableTerminalInstall
open RangeTree.RAM NativeNumericFormation NativeMergeCatalog NativeCatalogSortPass NativePublishTerminalCatalog
open NativeSortAndInstallTerminal (Parameters Table Decoded Kept fields)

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
      BEval (cap σ) (NativeSortAndInstallTerminal.program m.compare) s cost d ∧ out.Perm xs ∧
      out=xs.mergeSort (fun a b=>decide (m.key a ≤ m.key b)) ∧
      NativeBuildTerminalCatalog.abstractEntries back (out.map decode) =
        (NativeBuildTerminalCatalog.abstractEntries back (xs.map decode)).mergeSort (fun x y=>x.2≤y.2) ∧
      NativeCatalogLookup.rowsAt a.destination ((out.map decode).map Entry.row) d.mem ∧
      AnchorTerminalPostings.prefixLists a.arena a.origin a.side a.domain d (fun i=>IndexedErrata.positions i 0 (NativeBuildTerminalCatalog.abstractEntries back (out.map decode))) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀ j,128 ≤ j → m.held j → ¬NativeCatalogSortPass.control m j →
        outside src xs.length j → outside dst xs.length j →
        NativePublishTerminalCatalog.untouched a.arena a.bank a.destination xs.length j →
        AnchorTerminalPostings.outside a.arena a.origin a.side a.domain j → d.mem j=s.mem j)) ∧ (∀cmp,cmp.room → (NativeSortAndInstallTerminal.program cmp).room)
end DynApproxIdx.Main.NativeStableTerminalInstall


