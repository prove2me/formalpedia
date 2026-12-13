-- Prove2me | Definitions.hex_55.hex_cf.Def_DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryImage
-- name    : DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:49:46.523322+00:00
-- url     : https://prove2.me/theorems/55cfb7be-93a9-567e-beb5-be5355050028
-- title:
--   The complete global dictionary image survives patch-buffer preparation
-- statement:
--   Buffer preparation leaves the shared allocation cursor and global dictionary root unchanged and preserves every global table record. Therefore the dictionary remains placed at the header root, modeled by the same vocabulary, with all reachable records above the safe-memory floor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Global dictionary preparation invariant in the proof of Theorem 1.1.

import Definitions.hex_30.hex_4a.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryImage
import Definitions.hex_3d.hex_13.Def_DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryFloor

namespace DynApproxIdx.Main.NativeGoodPreparedGlobalDictionaryImage
open NativeGoodGlobalDictionaryImage NativeGoodPreparedGlobalDictionaryFloor
open NativePrepareEditPatchBuffers NativePatchWindowLoad NativeRunBoundaries
open NumericParsePass OrderedNameTable SignatureArena SignatureProvenance
open NativeSignatureReachabilityTransport FixedScaleController DualPatchFringes RangeTree.RAM

/-- Buffer preparation leaves the header cursor/root and all global dictionary records intact,
so the full placed/modelled/floored dictionary image remains available to the compiler. -/
def Spec : Prop :=
  ∀ (σ B R top U : ℕ) (s d : NatState) (op : FragmentPass)
    (i bo bn : ℕ) (x : Table) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (before after : List ℕ) (width : ℕ → ℕ) (side : ℕ → Bool),
    R = RangeTree.RAM.cap σ → Holds σ B top s → 160 ≤ U → top ≤ U →
    DualPatchFringes.scratch U + 67 ≤ bo - 3 →
    DualPatchFringes.scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn x dec name before after width side s d →
    Holds σ B top d

end DynApproxIdx.Main.NativeGoodPreparedGlobalDictionaryImage


