-- Prove2me | Definitions.hex_d5.hex_8d.Def_DynApproxIdx_Main_NativeRelayPatchPair
-- name    : DynApproxIdx_Main_NativeRelayPatchPair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:27:30.160304+00:00
-- url     : https://prove2.me/theorems/d58da10a-8118-5506-9984-e0cb3fa05dd2
-- title:
--   Physical relay of both parent patch windows
-- statement:
--   The two verified relays materialize both compact patch windows and the complete final width plane. The second relay preserves the compact data written by the first.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_ca.hex_4e.Def_DynApproxIdx_Main_NativeAdvanceEditPatchHeader

namespace DynApproxIdx.Main.NativeRelayPatchPair
open DynBrooks RangeTree.RAM FixedScaleController NativePatchWindowLoad DualPatchFringes NativePatchRelay NativeRelayLoadedPatch
open NativeNumericFormation NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable

def program := Cmd.seq (NativeRelayLoadedPatch.program .old) (NativeRelayLoadedPatch.program .new)

def Frame (U dst : ℕ) (t : Table) (rs : List Item) (s d : NatState) :=
  ∀i,i∉NativeRelayLoadedPatch.changed → (i < dst ∨ dst+3*rs.length ≤ i) → (∀id∈(pack t rs).1,i≠widths U+id) → d.mem i=s.mem i

def Continue (R U oldDst newSrc newDst bits : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (old new : List Item)
    (L' L'' symbols : List ParseSymbol) (s : NatState) :=
  ∀u:NatState,Frame U oldDst t old s u → widthPlane (widths U) u.mem L' →
    let t':=(pack t old).2
    Ready R U newSrc newDst bits .new w side t' new L' L'' symbols u ∧
    sep oldDst (3*old.length) newDst (3*new.length) ∧ sep oldDst (3*old.length) (widths U) L''.length

def Spec := (∀ (R U oldSrc oldDst newSrc newDst bits : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (old new : List Item)
    (L L' L'' symbols more : List ParseSymbol) (s : NatState),
  Ready R U oldSrc oldDst bits .old w side t old L L' symbols s → Continue R U oldDst newSrc newDst bits w side t old new L' L'' more s →
  ∃ d,BEval R program s (10*(old.length+new.length)+16) d ∧ d.input=s.input ∧ d.output=s.output ∧
    wordsAt d.mem oldDst (source (spelling L') side (pack t old).1) ∧
    wordsAt d.mem newDst (source (spelling L'') side (pack (pack t old).2 new).1) ∧ widthPlane (widths U) d.mem L'' ∧
    ∀i,i∉NativeRelayLoadedPatch.changed → (i < oldDst ∨ oldDst+3*old.length ≤ i) → (i < newDst ∨ newDst+3*new.length ≤ i) →
      (∀id∈(pack t old).1,i≠widths U+id) → (∀id∈(pack (pack t old).2 new).1,i≠widths U+id) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeRelayPatchPair


