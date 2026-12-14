-- Prove2me | Definitions.hex_63.hex_4d.Def_DynApproxIdx_Main_NativeFirstRawEditRun
-- name    : DynApproxIdx_Main_NativeFirstRawEditRun
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:47:28.115419+00:00
-- url     : https://prove2.me/theorems/634d38f8-7acd-58bd-8c7e-4cb0da7d7114
-- title:
--   Execution of the first insertion in the bounded raw arena
-- statement:
--   For a valid first insertion into an initialized empty raw image, the fixed program establishes a live raw tree for the singleton text, a vocabulary of length one and a positive dictionary root. Its allocation and execution costs obey the stated per-edit bounds. Input, output and every heap cell outside the setup and edit footprints are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_88.hex_73.Def_DynApproxIdx_Main_NativeFirstRawEdit

namespace DynApproxIdx.Main.NativeFirstRawEdit
open RangeTree.RAM
open NativeFallbackWindowCapacity (arena inverse initialTop Room)
open NativeRejectedHardQuery (flagCell)

/-- Enter the raw edit routine with its mode flag raised after initial setup.
The caller can use the completed raw edit from either parse mode. -/
def run : Cmd :=
  .seq program (.seq (.store (.lit flagCell) 1) NativeRunRejectedEdit.program)

open NativeEnterRejectedMode (width middle descriptor config)
open NativeLetterIngress (Edit allocated duration)
open NativeRawBaseEditMeaning (replacement edited)
open NativeRawBaseReplacement (used)
open NativeFallbackWindowCapacity (perEdit)
open FixedScaleController (header directory)
open SignatureArena (spliceWords spliceTicks)

def RunSpec : Prop :=
  (∀ (s sc M N a : ℕ) (z : NatState),
    let e := Edit.insertion a
    let U := arena s
    let inv := inverse s
    let top := initialTop s
    Room s sc M N → 1 ≤ N → a ≤ sc →
    z.mem (header+1) = s → s < cap sc →
    z.mem (header+9) = 0 → z.mem directory = 0 →
    z.mem (header+3) = 0 → z.mem flagCell = 0 →
    z.mem 4 = e.tag → z.mem 45 = 0 → e.rawInput z →
    ∃ (cost endAt id : ℕ) (d : NatState) (L : List ParseSymbol),
      BEval (cap sc) run z cost d ∧
      cost ≤ 14 + (duration none none e + 35 + spliceTicks none (replacement e id) 0 0) ∧
      endAt + 18 ≤ top + perEdit s M ∧ endAt ≤ width U ∧
      L.length = 1 ∧ 0 < d.mem (header+9) ∧
      NativeRejectedLive.Live (cap sc) U inv (e.radix 3) endAt (e.dictionary none)
        L (edited e none 0 id) [a] d ∧
      d.input = z.input ∧ d.output = z.output ∧
      (∀ j, 128 ≤ j → j ∉ layout.map Prod.fst → j ≠ flagCell →
        ¬ NativeRunRejectedEdit.writes (width U) inv (middle U) (descriptor U) top endAt id j →
        d.mem j = z.mem j)) ∧ run.room

end DynApproxIdx.Main.NativeFirstRawEdit


