-- Prove2me | Definitions.hex_ab.hex_67.Def_DynApproxIdx_Main_NativeStableTerminalOffset
-- name    : DynApproxIdx_Main_NativeStableTerminalOffset
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:44.865428+00:00
-- url     : https://prove2.me/theorems/ab67dc50-d749-54cd-934e-9e62ff094f6c
-- title:
--   Stably sort and install terminal keys at their prepared dictionary coordinates
-- statement:
--   The native program follows the actual selected sort bank, reads the saved frame pointer, and appends sorted owners at the global cursor while preserving the original posting prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_17.hex_b8.Def_DynApproxIdx_Main_NativeSortAndInstallTerminal
import Definitions.hex_87.hex_2a.Def_DynApproxIdx_Main_NativeStableCatalogSort
import Definitions.hex_eb.hex_d4.Def_DynApproxIdx_Main_NativePublishErrataCatalogOffset

namespace DynApproxIdx.Main.NativeStableTerminalOffset
open RangeTree.RAM NativeNumericFormation NativeMergeCatalog NativeCatalogSortPass NativePublishTerminalCatalog
open NativeSortAndInstallTerminal (Parameters Table Decoded Kept fields)

def loadFrame := Cmd.set 63 (NativeRopePrefix.value 24)
def program (cmp : Cmd) := Cmd.seq (NativeSortCatalog.program cmp)
  (.seq NativeSortAndInstallTerminal.prepare (.seq loadFrame NativePublishErrataCatalogOffset.program))

def Spec := (∀ (back : Bool) (σ src dst frame : ℕ) (m : Model) (a : Parameters) (prior : List ErrataBuckets.Entry) (xs : List ℕ) (decode : ℕ→Entry) (s : NatState),
    m.R=cap σ → Stable m → Oracle m → Fit m src dst xs.length → 2*(xs.length+1) < m.R → m.g+24 < m.R → frame < m.R →
    NativeSortCatalog.Ready m src dst xs.length s → wordsAt s.mem src xs → (∀i∈xs,i < m.R) →
    Table m a xs.length s → s.mem (m.g+24)=frame → m.held (m.g+24) →
    outside src xs.length (m.g+24) → outside dst xs.length (m.g+24) → (∀v∈fields,m.writable v.1) → (∀v∈a.header xs.length,v < m.R) → Kept m src dst xs.length →
    (∀p∈xs,(decode p).key.descriptor=p ∧ (decode p).key.text back=m.key p) →
    (∀ (base : ℕ) (out : List ℕ) (u : NatState),out.Perm xs → (base=src ∨ base=dst) → u.mem 63=frame →
      Decoded a base xs.length u → wordsAt u.mem base out →
      NativePublishErrataCatalogOffset.Input back (cap σ) frame a.arena a.bank a.origin a.side a.domain base a.destination prior (out.map decode) u) →
    ∃ (cost : ℕ) (d : NatState) (out : List ℕ),
      cost ≤ 19+14*xs.length+NativeSortCatalog.Rate m xs.length*Nat.clog 2 (max 1 xs.length) ∧
      BEval (cap σ) (NativeStableTerminalOffset.program m.compare) s cost d ∧ out.Perm xs ∧
      out=xs.mergeSort (fun a b=>decide (m.key a ≤ m.key b)) ∧
      NativeBuildTerminalCatalog.abstractEntries back (out.map decode) =
        (NativeBuildTerminalCatalog.abstractEntries back (xs.map decode)).mergeSort (fun x y=>x.2≤y.2) ∧
      NativeCatalogLookup.rowsAt a.destination ((out.map decode).map Entry.row) d.mem ∧
      AnchorTerminalPostings.prefixLists a.arena a.origin a.side a.domain d (fun i=>IndexedErrata.positions i 0 (prior++NativeBuildTerminalCatalog.abstractEntries back (out.map decode))) ∧
      d.mem (frame+24)=prior.length+xs.length ∧ d.mem 63=frame ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀ j,128 ≤ j → j≠frame+24 → m.held j → ¬NativeCatalogSortPass.control m j →
        outside src xs.length j → outside dst xs.length j →
        NativePublishTerminalCatalog.untouched a.arena a.bank a.destination xs.length j →
        AnchorTerminalPostings.outside a.arena a.origin a.side a.domain j → d.mem j=s.mem j)) ∧ (∀cmp,cmp.room → (NativeStableTerminalOffset.program cmp).room)
end DynApproxIdx.Main.NativeStableTerminalOffset


