-- Prove2me | Definitions.hex_ff.hex_73.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInput
-- name    : DynApproxIdx_Main_NativeParseLevelsCompilerInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T19:27:21.440187+00:00
-- url     : https://prove2.me/theorems/ff735952-952e-51f1-ace1-8a1a586ff6f6
-- title:
--   Persistent and transient facts assemble directory-repair input
-- statement:
--   For one selected level, the persistent parse image gives the stored row, dictionary tree, arena health and source floor. The compiled edit input gives the replacement buffer, side-bit plane and capacity bounds. Together with the selected row controls, a high-water certificate and the exact job-plane layout, these data satisfy every precondition of directory repair.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale dynamic approximate text indexing; persistent parse images and measured directory repair.

import Definitions.hex_c2.hex_bd.Def_DynApproxIdx_Main_NativeParseLevelsSoundAdvance

namespace DynApproxIdx.Main.NativeParseLevelsCompilerInput
open FixedScaleController DirectoryParseRepair NativeCompiledParseEdit NativeParseLevels
open NativeParseLevelsSoundAdvance NativeNumericFormation
open OrderedNameTable NativeMeasuredSplice RangeTree.RAM

/-- The persistent parse image supplies the selected row's structural facts, while the actual
compiled-edit input supplies the transient replacement buffers and their arena arithmetic. With
the separately maintained high-water and job-plane facts, together they form the full input
required by the directory-repair program. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState)
    (j : ℕ) (op : FragmentPass) (a : Arena) (row : PassRow) (x : Table)
    (q bitBase i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (rs : List NativeReplacementTree.Row) (old : Finset ℕ),
    ImageWithSound ops arenas D H top U rows xs dones decs names s →
    j < H → op = ops j → a = arenaAt ops arenas j → row = rows j → x = xs j →
    old = doneAt ops dones j →
    DirectoryParseRepair.before j H D top U i n q rs.length row s.mem →
    DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) old →
    a.jobs = 67*U → bitBase = DirectoryParseRepair.sideBase U H row →
    NativeCompiledParseEdit.Input (NativeParseInfo.kind op) a top q bitBase x i n width side rs old s →
    DirectoryParseRepair.Input (NativeParseInfo.kind op) a j H D top U q row x i n width side rs old s

end DynApproxIdx.Main.NativeParseLevelsCompilerInput


