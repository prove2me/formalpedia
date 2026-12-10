-- Prove2me | Definitions.hex_bf.hex_70.Def_DynApproxIdx_Main_NativeErrataSuffixRows
-- name    : DynApproxIdx_Main_NativeErrataSuffixRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:25:37.527877+00:00
-- url     : https://prove2.me/theorems/bf7026fa-5009-591d-bd3e-d15e151a0f6f
-- title:
--   Materialize a suffix or tail as one physical child row
-- statement:
--   The fixed recipe emits exactly one child entry. Its word is the suffix after the common depth or after the following symbol, with the original owner.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_25.hex_cc.Def_DynApproxIdx_Main_NativeErrataPackedGroup

namespace DynApproxIdx.Main.NativeErrataSuffixRows
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayload (Form material pieces tasks)
open NativeErrataDivergenceEntries (Layout prepared)
open NativeErrataPackedGroup (Recipe Step)
open NativeCatalogSliceBatch (capacity)
open NativeCatalogSliceWindow (spell)
open NativeNumericFormation (wordsAt)

def form (dropHead : Bool) : Form := if dropHead then .tail else .suffix
def recipe (back dropHead : Bool) (atDepth : ℕ) : Recipe :=
  ⟨NativeErrataDivergenceEntries.emit back 0 [form dropHead],fun _=>atDepth,fun _=>[form dropHead]⟩

def Spec : Prop :=
  (∀ (back dropHead : Bool) (R table rows links vectors stride atDepth : ℕ) (ref : Key) (x : Entry) (s : NatState),
    Layout R rows links vectors stride s →
    6*capacity (tasks back ref x.key atDepth (pieces (form dropHead))) ≤ stride →
    NativeConstructErrataEntry.Input back R table vectors atDepth rows links ref x (form dropHead)
      (prepared rows links vectors stride 0 s) →
    Step back R table rows links vectors stride ref (recipe back dropHead atDepth) x s) ∧
  (∀ (back dropHead : Bool) (ref : Key) (x : Entry) (atDepth : ℕ),
    NativeErrataSliceCopies.valid back x.key.slices →
    spell back (material back ref x.key atDepth (form dropHead)) =
      (x.key.text back).drop (atDepth+(if dropHead then 1 else 0))) ∧
  ∀back dropHead atDepth,((recipe back dropHead atDepth).program).room
end DynApproxIdx.Main.NativeErrataSuffixRows


