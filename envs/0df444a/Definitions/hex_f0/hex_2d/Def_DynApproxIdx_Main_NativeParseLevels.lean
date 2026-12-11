-- Prove2me | Definitions.hex_f0.hex_2d.Def_DynApproxIdx_Main_NativeParseLevels
-- name    : DynApproxIdx_Main_NativeParseLevels
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T10:59:10.13771+00:00
-- url     : https://prove2.me/theorems/f02d8c4b-bcde-5efb-b126-190629aa1771
-- title:
--   The persistent permanent parse with one measured arena per parse mode
-- statement:
--   The persistent permanent parse in memory has a shared cursor, one measured arena and set of placed records for each parse mode (runs and halves), a directory of pass rows, and at every level the stored row and the level's dictionary tree placed at it, ready for lookup and root access, with faithful contexts and a healthy arena of the level's mode. Together with the window data of an edit at a level, it gives the input of the dual patch fringes at that level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeParseLevels
open FixedScaleController DirectoryParseRepair NativeEditFringes NativeNumericFormation NativeRunBoundaries
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable MeasuredParseEndpoints
open DualPatchFringes

/-- The arena of a level: run levels and half levels have separate measured arenas, each with
its own companion plane. -/
def arenaAt (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (j : ℕ) : Arena := arenas (NativeParseInfo.kind (ops j))
/-- The placed records of a level's mode. -/
def doneAt (ops : ℕ → FragmentPass) (dones : Pass → Finset ℕ) (j : ℕ) : Finset ℕ := dones (NativeParseInfo.kind (ops j))

/-- The persistent permanent parse in memory: a shared cursor `top`, one measured arena and set
of placed records per parse mode, a directory of `H` pass rows at `D`, and at every level `j` the
stored row, the level's dictionary tree placed at its row, ready for lookup and root access, with
faithful parse contexts and a healthy arena of the level's mode. -/
structure Image (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ) (rows : ℕ → PassRow)
    (xs : ℕ → Table) (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (s : NatState) : Prop where
  directory : 160 ≤ D
  sourceFloor : minSource D H ≤ top
  levels : ∀ j<H,
    let a:=arenaAt ops arenas j
    let done:=doneAt ops dones j
    Enough a ∧ top ≤ a.limit ∧ a.limit=U ∧ H=a.heightBound ∧ scratch U+67<a.R ∧
    MeasuredSpliceCompanion.base a.C a.limit+32 ≤ scratch U+16 ∧ (rows j).companion=a.C ∧
    sideBase U H (rows j)<a.R ∧ scratch U+67 ≤ sideBase U H (rows j) ∧ rowAt s.mem D j (rows j) ∧
    SignatureArena.optionPlaced a.B a.R top s (rowAddress D j) (xs j) ∧
    Healthy (NativeParseInfo.kind (ops j)) a top s.mem done ∧ rootReady s.mem done (rowAddress D j) (xs j) ∧
    lookupReady (NativeParseInfo.kind (ops j)) a s.mem (rowAddress D j) (xs j) ∧
    ∀ t∈xs j,PreparedParseContexts.faithful (ops j) (decs j) (names j) (SignatureArena.encode t)

/-- The persistent parse image and the edit-specific window data of level `j` give the input
of the dual patch fringes at that level. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState)
    (j i bo bn : ℕ) (before after : List ℕ) (w : ℕ→ℕ) (side : ℕ→Bool),
    Image ops arenas D H top U rows xs dones decs names s → j<H →
    let a:=arenaAt ops arenas j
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
    DualPatchFringes.Input (ops j) a D j H top U (rows j) (xs j) (doneAt ops dones j) (decs j) (names j) i bo bn before after w side s
end DynApproxIdx.Main.NativeParseLevels


