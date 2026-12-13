-- Prove2me | Definitions.hex_3d.hex_13.Def_DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryFloor
-- name    : DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T06:33:40.347833+00:00
-- url     : https://prove2.me/theorems/3d138bc7-28f4-595b-b807-e5f644c50cde
-- title:
--   The global dictionary record floor survives patch-buffer preparation
-- statement:
--   A separately placed global name dictionary remains safely above the source floor after patch-buffer preparation, including when its root pointer is loaded into the compiler register.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal memory-layout lemma for the implementation of Theorem 1.1.

import Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers
import Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport

namespace DynApproxIdx.Main.NativeGoodPreparedGlobalDictionaryFloor
open FixedScaleController DirectoryParseRepair NativePrepareEditPatchBuffers
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes
open SignatureArena SignatureProvenance NativeSignatureReachabilityTransport
open NativePatchWindowLoad RangeTree.RAM

/-- A separately placed global name dictionary keeps its source floor through patch-buffer
preparation. This table is distinct from the per-level parse table. -/
def Spec : Prop :=
  ∀ (R B top U : ℕ) (s d : NatState) (op : FragmentPass)
    (i bo bn : ℕ) (x : Table) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (before after : List ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (dictionary : Table),
    160 ≤ U → top ≤ U →
    optionPlaced B R top s (header + 9) dictionary →
    (∀ p ∈ SignatureProvenance.optional s (header + 9) dictionary, 160 ≤ p) →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn x dec name before after width side s d →
    ∀ p ∈ SignatureProvenance.optional (d.put 50 (d.mem (header + 9))) 50 dictionary, 160 ≤ p

end DynApproxIdx.Main.NativeGoodPreparedGlobalDictionaryFloor


