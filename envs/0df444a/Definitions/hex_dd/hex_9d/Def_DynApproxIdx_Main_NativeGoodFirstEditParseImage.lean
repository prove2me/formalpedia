-- Prove2me | Definitions.hex_dd.hex_9d.Def_DynApproxIdx_Main_NativeGoodFirstEditParseImage
-- name    : DynApproxIdx_Main_NativeGoodFirstEditParseImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:39:21.549193+00:00
-- url     : https://prove2.me/theorems/dd9dbd0b-3583-5d9d-b7d1-0b3bf928e055
-- title:
--   The non-letter parse image survives the full prepared first-edit prefix
-- statement:
--   The good-edit ingress first writes five scalar setup cells, then runs the raw letter edit and installs the edit-directory controls. If the arena and source regions are separated from those writes as specified by the prepared-frame condition, the persistent parse image survives both prefixes. This supplies a post-edit image for the first parse repair.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_98.hex_50.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrame
import Definitions.hex_38.hex_30.Def_DynApproxIdx_Main_NativeGoodParseImageIngressFrame

namespace DynApproxIdx.Main.NativeGoodFirstEditParseImage
open NativeGoodPreparedParseFrame NativeGoodParseImageIngressFrame
open NativeParseLevelsNoLetter NativeParseLevels NativeLetterIngress NativeStartEditDirectory
open DirectoryParseRepair NativeMeasuredSplice
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- Carry an initialized parse image across both good-edit setup prefixes: first the five
scalar ingress stores, then the bounded raw edit ingress and its directory controls. -/
def Spec : Prop :=
  ∀ (R U inv : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H parseTop : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (imageState setupState rawState finalState : NatState)
    (high : ∀ mo, highReady (minSource D H) (dones mo))
    (B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (T : List ℕ) (words : ℕ) (L' : List ParseSymbol),
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names imageState →
    160 ≤ U →
    BEval R (NativeGoodEditIngressProgram.program U inv) imageState 5 setupState →
    Prepared R B top wb bo bn row rb i t L e T setupState rawState finalState words L' →
    Safe R B top wb bo bn row rb i e words D parseTop
      (fun l => arenaAt ops arenas l) H rawState →
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names finalState

end DynApproxIdx.Main.NativeGoodFirstEditParseImage


