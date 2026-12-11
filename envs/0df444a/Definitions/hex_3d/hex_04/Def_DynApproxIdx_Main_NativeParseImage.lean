-- Prove2me | Definitions.hex_3d.hex_04.Def_DynApproxIdx_Main_NativeParseImage
-- name    : DynApproxIdx_Main_NativeParseImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T10:58:04.259259+00:00
-- url     : https://prove2.me/theorems/3d04dbe5-b946-5f7f-9c23-43968aca0fb5
-- title:
--   The persistent permanent parse image of the fixed-scale machine
-- statement:
--   The persistent permanent parse in memory consists of one measured arena with its cursor and placed records, a directory of pass rows, and at every level the stored row and the level's dictionary tree placed at it, ready for lookup and root access, with faithful parse contexts and a healthy arena. Together with the window data of an edit at a level, it gives the input of the dual patch fringes at that level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeParseImage
open FixedScaleController DirectoryParseRepair NativeEditFringes NativeNumericFormation NativeRunBoundaries
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable MeasuredParseEndpoints
open DualPatchFringes

/-- The persistent permanent parse in memory: one measured arena with cursor `top` and placed
records `done`, a directory of `H` pass rows at `D`, and at every level `j` the stored row, the
level's dictionary tree placed at its row, ready for lookup and root access, with faithful
parse contexts and a healthy arena for the level's mode. -/
structure ParseImage (ops : ℕ → FragmentPass) (a : Arena) (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (done : Finset ℕ) (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState) : Prop where
  arena : Enough a
  directory : 160 ≤ D
  sourceFloor : minSource D H ≤ top
  sourceCapacity : top ≤ a.limit
  heapLimit : a.limit=U
  height : H=a.heightBound
  extent : scratch U+67<a.R
  planeGap : MeasuredSpliceCompanion.base a.C a.limit+32 ≤ scratch U+16
  plane : ∀ j<H,(rows j).companion=a.C
  upperBits : ∀ j<H,sideBase U H (rows j)<a.R
  bottomBits : ∀ j<H,scratch U+67 ≤ sideBase U H (rows j)
  stored : ∀ j<H,rowAt s.mem D j (rows j)
  dictionary : ∀ j<H,SignatureArena.optionPlaced a.B a.R top s (rowAddress D j) (xs j)
  tree : ∀ j<H,Healthy (NativeParseInfo.kind (ops j)) a top s.mem done
  ready : ∀ j<H,rootReady s.mem done (rowAddress D j) (xs j)
  measured : ∀ j<H,lookupReady (NativeParseInfo.kind (ops j)) a s.mem (rowAddress D j) (xs j)
  faithful : ∀ j<H,∀ t∈xs j,PreparedParseContexts.faithful (ops j) (decs j) (names j) (SignatureArena.encode t)

/-- The persistent parse image and the edit-specific window data of level `j` give the input
of the dual patch fringes at that level. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (a : Arena) (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table) (done : Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState) (j i bo bn : ℕ) (before after : List ℕ)
    (w : ℕ→ℕ) (side : ℕ→Bool),
    ParseImage ops a D H top U rows xs done decs names s → j<H →
    windowData U (rows j) D j H i before.length after.length bo bn s.mem →
    i<a.R → before.length<a.R → after.length<a.R →
    Band a.R bo before → Band a.R bn after → scratch U+67 ≤ bo-3 → scratch U+67 ≤ bn-3 →
    (∀z,active bo before.length z → ¬active bn after.length z) →
    wordsAt s.mem bo (source w side before) → wordsAt s.mem bn (source w side after) →
    (let xs':=NativeEditFringes.sequence (decs j) (form (xs j))
     let l:=NativeEditFringes.left (ops j) (names j) (xs'.take i)
     let r:=NativeEditFringes.right (ops j) (names j) (xs'.drop (i+before.length))
     edgeCells a.R (widths U) (sideBase U H (rows j)) bo before.length w side s l r ∧
     edgeCells a.R (widths U) (sideBase U H (rows j)) bn after.length w side s l r ∧
     ∀id∈one l++one r,widths U+id < scratch U) →
    DualPatchFringes.Input (ops j) a D j H top U (rows j) (xs j) done (decs j) (names j) i bo bn before after w side s
end DynApproxIdx.Main.NativeParseImage


