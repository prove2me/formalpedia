-- Prove2me | Definitions.hex_3f.hex_62.Def_DynApproxIdx_Main_NativeFirstRawLedger
-- name    : DynApproxIdx_Main_NativeFirstRawLedger
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:49:57.430958+00:00
-- url     : https://prove2.me/theorems/3f62b4f9-9699-55c6-ba67-5c7e353ae5d4
-- title:
--   The fallback ledger after the first physical insertion
-- statement:
--   Let the first edit insert $a$ into the empty text and suppose the physical RAM endpoint matches its live raw tree and edit frame. With the prescribed cursor and capacity bounds and 32 spare setup cells in $X$, the endpoint satisfies the header for the one-letter text before commit and the full edit-indexed fallback ledger at edit count one.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger
import Definitions.hex_63.hex_4d.Def_DynApproxIdx_Main_NativeFirstRawEditRun

namespace DynApproxIdx.Main.NativeFirstRawLedger
open DynBrooks RangeTree.RAM
open FixedScaleController (header)
open FixedScaleDispatch (Header)
open NativeCellCountFrame (cellsIn)
open NativeFallbackWindowCapacity (arena inverse initialTop Room perEdit peak)
open NativeLetterIngress (Edit)
open NativeRawBaseEditMeaning (edited)
open NativeEnterRejectedMode (width middle descriptor)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger (FallbackAt)
open NativeFirstRawEdit (layout)

/-- Convert the first raw insertion's natural execution and its matching
physical endpoint into the edit-counted fallback image, before commit. -/
def Spec : Prop :=
  ∀ (w s k a sc M N X endAt id : ℕ) (L : List ParseSymbol)
    (c d : Config w) (z : NatState),
    let e := Edit.insertion a
    let U := arena s
    let inv := inverse s
    let top := initialTop s
    (c.mem header).toNat = k → (c.mem (header+1)).toNat = s →
    (c.mem (header+2)).toNat = 0 →
    (∀ A, cellsIn c.mem A + 32 ≤ (X : ℕ∞)) →
    Room s sc M N → 1 ≤ N → a ≤ sc →
    endAt + 18 ≤ top + perEdit s M → endAt ≤ width U → L.length = 1 →
    NativeRejectedLive.Live (cap sc) U inv (e.radix 3) endAt (e.dictionary none)
      L (edited e none 0 id) [a] z →
    (∀ j, 128 ≤ j → j ∉ layout.map Prod.fst → j ≠ flagCell →
      ¬ NativeRunRejectedEdit.writes (width U) inv (middle U) (descriptor U) top endAt id j →
      z.mem j = (c.mem j).toNat) →
    Matches z (view d) →
    Header d k [a].length 0 ∧ (d.mem (header+1)).toNat = s ∧
      FallbackAt sc M X (perEdit s M) N (peak s M) 1 [a] d.mem

end DynApproxIdx.Main.NativeFirstRawLedger


